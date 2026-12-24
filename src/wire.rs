use super::*;
use limits::BYTES;
use std::fs::{File, OpenOptions};
use std::io::{Read, Write};

const MAX: i128 = 10i128.pow(30);
const PARAM: &str = "\0parameter";

/// Read one JSON file within the 64 KiB wire limit.
pub fn read(path: impl AsRef<Path>) -> Result<V> {
    let mut data = String::new();
    File::open(path)?
        .take((BYTES + 1) as u64)
        .read_to_string(&mut data)?;
    parse_json(&data)
}

/// Decode external JSON, rejecting duplicate keys, reserved names and floats.
pub fn parse_json(text: &str) -> Result<V> {
    ensure!(text.len() <= BYTES, "input exceeds 64 KiB");
    decode(text)
}

// serde_json normally accepts duplicate keys. Inspect the quoted tokens,
// including escaped spellings, before allowing the object to become a map.
pub(crate) fn decode(text: &str) -> Result<V> {
    let mut keys = Vec::<Set<String>>::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'{' => keys.push(Set::new()),
            b'}' => {
                keys.pop().context("unexpected closing brace")?;
            }
            b'"' => {
                let start = i;
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
                ensure!(i < bytes.len(), "unclosed string");
                if text[i + 1..].trim_start().starts_with(':') {
                    let k: String = serde_json::from_str(&text[start..=i])?;
                    ensure!(
                        k != "$serde_json::private::Number" && k != PARAM,
                        "reserved key"
                    );
                    ensure!(
                        keys.last_mut().context("unexpected key")?.insert(k),
                        "duplicate JSON key"
                    );
                }
            }
            _ => (),
        }
        i += 1;
    }
    let v: V = serde_json::from_str(text)?;
    external(&v)?;
    Ok(v)
}

pub(crate) fn external(v: &V) -> Result<()> {
    fn walk(v: &V, depth: usize) -> Result<()> {
        ensure!(depth < 128, "input too deep");
        match v {
            V::Object(o) => {
                ensure!(
                    !o.contains_key(PARAM) && !o.contains_key("$serde_json::private::Number"),
                    "reserved key"
                );
                for x in o.values() {
                    walk(x, depth + 1)?;
                }
            }
            V::Array(a) => {
                for x in a {
                    walk(x, depth + 1)?;
                }
            }
            V::Number(n) => {
                ensure!(!n.as_str().contains(['.', 'e', 'E']), "expected integer");
                // Lean reads the JSON text back, and it writes zero as 0.
                ensure!(n.as_str() != "-0", "write 0 instead of -0");
            }
            _ => (),
        }
        Ok(())
    }
    walk(v, 0)
}

pub(crate) fn write_new(path: &Path, text: &str) -> Result<()> {
    OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)?
        .write_all(text.as_bytes())?;
    Ok(())
}

pub(crate) fn string(v: &V) -> Result<&str> {
    v.as_str().context("expected string")
}
pub(crate) fn array(v: &V) -> Result<&[V]> {
    Ok(v.as_array().context("expected list")?)
}
pub(crate) fn obj(v: &V) -> Result<&serde_json::Map<String, V>> {
    v.as_object().context("expected object")
}
pub(crate) fn has(v: &V, k: &str) -> bool {
    v.get(k).is_some()
}
pub(crate) fn fields(v: &V, names: &[&str]) -> Result<()> {
    let o = obj(v)?;
    ensure!(
        o.len() == names.len() && names.iter().all(|k| o.contains_key(*k)),
        "expected fields {names:?}"
    );
    Ok(())
}
pub(crate) fn identifier(name: &str) -> bool {
    let mut c = name.chars();
    c.next()
        .is_some_and(|x| x == '_' || unicode_ident::is_xid_start(x))
        && c.all(unicode_ident::is_xid_continue)
}
pub(crate) fn variable(name: &str) -> Result<()> {
    ensure!(
        identifier(name) && name.chars().count() <= 32,
        "invalid variable name"
    );
    Ok(())
}

pub(crate) fn op(v: &V) -> Result<(&str, &[V])> {
    let (head, args) = array(v)?.split_first().context("missing operator")?;
    Ok((string(head)?, args))
}

pub(crate) fn param(i: usize) -> V {
    j!({(PARAM):i})
}
pub(crate) fn index(v: &V) -> Option<u64> {
    v.get(PARAM)?.as_u64().filter(|i| *i < 8)
}
pub(crate) fn int(v: &V) -> Result<Z> {
    let V::Number(n) = v else {
        bail!("expected integer")
    };
    Ok(n.as_str().parse::<Z>()?)
}
pub(crate) fn value(z: impl ToString) -> V {
    V::Number(z.to_string().parse().expect("internal integer"))
}
pub(crate) fn small(v: &V) -> Result<i128> {
    let n = int(v)?.to_i128().context("integer too large")?;
    ensure!((-MAX..=MAX).contains(&n), "expected integer within ±10^30");
    Ok(n)
}
pub(crate) fn integer(v: &V) -> Result<()> {
    if index(v).is_none() {
        small(v)?;
    }
    Ok(())
}
pub(crate) fn number(v: &V) -> Result<String> {
    if let Some(i) = index(v) {
        return Ok(format!("_p{i}"));
    }
    let n = int(v)?;
    ensure!(n.abs() <= Z::from(64 * MAX), "invalid proof integer");
    Ok(format!("({n} : Int)"))
}
pub(crate) fn quote(s: &str) -> Result<String> {
    ensure!(
        (1..=32).contains(&s.len()) && s.bytes().all(|x| (32..127).contains(&x)),
        "invalid label"
    );
    Ok(format!(
        "\"{}\"",
        s.bytes().map(|b| format!("\\x{b:02x}")).collect::<String>()
    ))
}
pub(crate) fn literal(v: &V) -> Result<String> {
    match v {
        V::String(s) => quote(s),
        V::Bool(b) => Ok(b.to_string()),
        _ => {
            integer(v)?;
            number(v)
        }
    }
}

pub(crate) fn spaced(v: &V) -> String {
    match v {
        V::Array(xs) => format!("[{}]", xs.iter().map(spaced).collect::<Vec<_>>().join(", ")),
        V::Object(o) => format!(
            "{{{}}}",
            o.iter()
                .map(|(k, x)| format!("{}: {}", j!(k), spaced(x)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => v.to_string(),
    }
}
pub(crate) fn point(mut v: Vec<String>) -> String {
    let Some(last) = v.pop() else {
        return "()".into();
    };
    v.into_iter().rev().fold(last, |b, a| format!("({a}, {b})"))
}

pub(crate) fn sorted(v: &V) -> Result<Vec<&str>> {
    let mut names = obj(v)?.keys().map(String::as_str).collect::<Vec<_>>();
    names.sort();
    Ok(names)
}
pub(crate) fn collect<T>(xs: impl IntoIterator<Item = Result<T>>) -> Result<Vec<T>> {
    xs.into_iter().collect()
}
pub(crate) fn cartesian(axes: &[(String, Vec<V>)]) -> Vec<V> {
    let mut rows = vec![j!({})];
    for (name, values) in axes {
        let mut next = Vec::new();
        for row in rows {
            for v in values {
                let mut new = row.clone();
                new[name] = v.clone();
                next.push(new);
            }
        }
        rows = next;
    }
    rows
}
