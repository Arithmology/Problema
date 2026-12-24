/-!
Texts as the kernel reads them. A certificate quotes its question twice, as
JSON and as controlled English. This file holds what both share: the bytes of a
text, words, and the data that a JSON text describes.

`Json.read` is the reader. The kernel never has to run it: `Json.read_write`
says that a written text is read back as the same data, for all data. So a
certificate only writes its data and compares letters.
-/

namespace Problema

/-- The bytes of a text. -/
def codes (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

namespace Word

/-- A word is a number. Its digits in base 256 are its bytes, the first one
lowest, so that the kernel compares words by comparing numbers. -/
def pack : List Nat → Nat
  | [] => 0
  | c :: cs => c + 256 * pack cs

/-- The lowest digits of a number up to its last one, at most `n` of them. -/
def take : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => if w = 0 then [] else w % 256 :: take n (w / 256)

def bytes (w : Nat) : List Nat := take w w

theorem take_eq (n : Nat) {w : Nat} (h : w ≤ n) : take n w = bytes w := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    rw [bytes]
    match n, w with
    | 0, 0 => rfl
    | n + 1, 0 => rfl
    | n + 1, w + 1 =>
      simp only [take, Nat.add_one_ne_zero, ite_false]
      congr 1
      by_cases hn : w = n
      · subst hn; rfl
      · rw [ih n (by omega) (by omega), ih w (by omega) (by omega)]

theorem bytes_eq (w : Nat) : bytes w = if w = 0 then [] else w % 256 :: bytes (w / 256) := by
  cases w with
  | zero => rfl
  | succ w => rw [bytes, take, take_eq w (by omega)]

theorem pack_bytes (w : Nat) : pack (bytes w) = w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    rw [bytes_eq]
    split
    · simp [pack, *]
    · rw [pack, ih (w / 256) (by omega)]
      omega

end Word

open Lean in
/-- `w!"rank"` is the word with these letters. -/
macro:max "w!" s:str : term =>
  return ⟨Syntax.mkNatLit (s.getString.toUTF8.toList.foldr (fun b n => n * 256 + b.toNat) 0)⟩

mutual
/-- What a JSON text describes. -/
inductive Data where
  | word (w : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | list (xs : Items)
  | object (fs : Fields)
/-- The elements of a list. -/
inductive Items where
  | nil
  | cons (x : Data) (xs : Items)
/-- The named values of an object. -/
inductive Fields where
  | nil
  | cons (name : Nat) (x : Data) (fs : Fields)
end

/-- Drop a known beginning. -/
def strip : List Nat → List Nat → Option (List Nat)
  | [], cs => some cs
  | _ :: _, [] => none
  | w :: ws, c :: cs => if w = c then strip ws cs else none

theorem strip_append (w k : List Nat) : strip w (w ++ k) = some k := by
  induction w <;> simp_all [strip]

namespace Json

/-- Decimal digits, the highest first. -/
def digits (n : Nat) : List Nat :=
  if n < 10 then [48 + n] else digits (n / 10) ++ [48 + n % 10]

def number : Int → List Nat
  | .ofNat n => digits n
  | .negSucc n => 45 :: digits (n + 1)

/-- A quotation mark and a backslash inside a string follow a backslash. -/
def escape : List Nat → List Nat
  | [] => []
  | c :: cs => if c = 34 ∨ c = 92 then 92 :: c :: escape cs else c :: escape cs

def quote (w : Nat) : List Nat := 34 :: (escape (Word.bytes w) ++ [34])

def truth (b : Bool) : List Nat :=
  if b then [116, 114, 117, 101] else [102, 97, 108, 115, 101]

/-- A comma and a colon. The statement in English puts a space behind them. -/
def comma (gap : Bool) : List Nat := if gap then [44, 32] else [44]
def colon (gap : Bool) : List Nat := if gap then [58, 32] else [58]

mutual
/-- The text of some data. -/
def write (gap : Bool) : Data → List Nat
  | .word w => quote w
  | .int i => number i
  | .bool b => truth b
  | .list xs => 91 :: items gap true xs
  | .object fs => 123 :: fields gap true fs
/-- The elements of a list and its closing bracket. -/
def items (gap first : Bool) : Items → List Nat
  | .nil => [93]
  | .cons x xs => (if first then [] else comma gap) ++ write gap x ++ items gap false xs
/-- The fields of an object and its closing brace. -/
def fields (gap first : Bool) : Fields → List Nat
  | .nil => [125]
  | .cons n x fs => (if first then [] else comma gap) ++ quote n ++ colon gap ++ write gap x ++
      fields gap false fs
end

/-- Read digits, given the value of the digits before them. -/
def natural (n : Nat) : List Nat → Nat × List Nat
  | [] => (n, [])
  | c :: cs => if 48 ≤ c ∧ c ≤ 57 then natural (n * 10 + (c - 48)) cs else (n, c :: cs)

/-- Read up to the closing quotation mark. A backslash keeps the next letter. -/
def string (keep : Bool) : List Nat → Option (List Nat × List Nat)
  | [] => none
  | c :: cs =>
    if keep = false ∧ c = 34 then some ([], cs)
    else if keep = false ∧ c = 92 then string true cs
    else (string false cs).map fun (w, r) => (c :: w, r)

/-- Read a string, a number, `true` or `false`. -/
def atom : List Nat → Option (Data × List Nat)
  | [] => none
  | c :: cs =>
    if c = 34 then (string false cs).map fun (w, r) => (.word (Word.pack w), r)
    else if c = 116 then (strip [114, 117, 101] cs).map fun r => (.bool true, r)
    else if c = 102 then (strip [97, 108, 115, 101] cs).map fun r => (.bool false, r)
    else if c = 45 then
      let (n, r) := natural 0 cs
      some (.int (-n), r)
    else if 48 ≤ c ∧ c ≤ 57 then
      let (n, r) := natural 0 (c :: cs)
      some (.int n, r)
    else none

mutual
/-- Read some data at the beginning of a text. The first number bounds the depth. -/
def value (gap : Bool) : Nat → List Nat → Option (Data × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, c :: cs =>
    if c = 91 then (elements gap true f cs).map fun (xs, r) => (.list xs, r)
    else if c = 123 then (members gap true f cs).map fun (fs, r) => (.object fs, r)
    else atom (c :: cs)
def elements (gap first : Bool) : Nat → List Nat → Option (Items × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip [93] cs with
    | some r => some (.nil, r)
    | none => do
      let cs ← strip (if first then [] else comma gap) cs
      let (x, cs) ← value gap f cs
      let (xs, cs) ← elements gap false f cs
      some (.cons x xs, cs)
def members (gap first : Bool) : Nat → List Nat → Option (Fields × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip [125] cs with
    | some r => some (.nil, r)
    | none => do
      let cs ← strip ((if first then [] else comma gap) ++ [34]) cs
      let (n, cs) ← string false cs
      let cs ← strip (colon gap) cs
      let (x, cs) ← value gap f cs
      let (fs, cs) ← members gap false f cs
      some (.cons (Word.pack n) x fs, cs)
end

/-- Read a JSON text without spaces. Another spelling of the same data is refused. -/
def read (s : String) : Option Data :=
  match value false (codes s).length (codes s) with
  | some (d, []) => if write false d = codes s then some d else none
  | _ => none

/-- A number ends where no digit follows. -/
def Stop : List Nat → Prop
  | [] => True
  | c :: _ => ¬ (48 ≤ c ∧ c ≤ 57)

theorem natural_digits (n : Nat) (k : List Nat) : natural 0 (digits n ++ k) = natural n k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rw [digits]
    split
    · rw [List.cons_append, List.nil_append, natural, ite_eq_left (by omega)]
      congr 1; omega
    · rw [List.append_assoc, ih (n / 10) (by omega), List.cons_append, List.nil_append, natural,
        ite_eq_left (by omega)]
      congr 1; omega

theorem natural_stop (n : Nat) {k : List Nat} (h : Stop k) : natural n k = (n, k) := by
  cases k with
  | nil => rfl
  | cons c k => exact ite_eq_right h

theorem string_escape (w k : List Nat) : string false (escape w ++ 34 :: k) = some (w, k) := by
  induction w with
  | nil => simp [escape, string]
  | cons c w ih =>
    rw [escape]
    split
    · rcases ‹c = 34 ∨ c = 92› with rfl | rfl <;> simp [string, ih]
    · simp_all [string]

theorem digits_head (n : Nat) : ∃ c cs, digits n = c :: cs ∧ 48 ≤ c ∧ c ≤ 57 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · exact ⟨_, _, rfl, by omega, by omega⟩
    · obtain ⟨c, cs, h, hc⟩ := ih (n / 10) (by omega)
      exact ⟨c, cs ++ [48 + n % 10], by rw [h, List.cons_append], hc⟩

/-- A word, a number or a truth value is read back. -/
theorem atom_word (w : Nat) (k : List Nat) : atom (quote w ++ k) = some (.word w, k) := by
  simp [quote, atom, string_escape, Word.pack_bytes]

theorem atom_truth (b : Bool) (k : List Nat) : atom (truth b ++ k) = some (.bool b, k) := by
  cases b <;> simp [truth, atom, strip]

theorem atom_number (i : Int) {k : List Nat} (h : Stop k) :
    atom (number i ++ k) = some (.int i, k) := by
  cases i with
  | ofNat n =>
    obtain ⟨c, cs, hd, h48, h57⟩ := digits_head n
    have hn := natural_digits n k
    rw [natural_stop n h, hd, List.cons_append] at hn
    rw [number, hd, List.cons_append, atom]
    simp [hn, show ¬ c = 34 by omega, show ¬ c = 116 by omega, show ¬ c = 102 by omega,
      show ¬ c = 45 by omega, h48, h57]
  | negSucc n =>
    simp [number, atom, natural_digits, natural_stop _ h]
    omega

/-- No text begins like the end of a list or of an object. -/
theorem write_head (gap : Bool) (d : Data) :
    ∃ c cs, write gap d = c :: cs ∧ c ≠ 93 ∧ c ≠ 125 := by
  cases d with
  | word w => exact ⟨_, _, by rw [write, quote], by decide, by decide⟩
  | int i =>
    cases i with
    | ofNat n =>
      obtain ⟨c, cs, hd, h48, h57⟩ := digits_head n
      exact ⟨c, cs, by rw [write, number, hd], by omega, by omega⟩
    | negSucc n => exact ⟨_, _, by rw [write, number], by decide, by decide⟩
  | bool b => cases b <;> exact ⟨_, _, by rw [write, truth]; rfl, by decide, by decide⟩
  | list xs => exact ⟨_, _, by rw [write], by decide, by decide⟩
  | object fs => exact ⟨_, _, by rw [write], by decide, by decide⟩

theorem stop_items (gap : Bool) (xs : Items) (k : List Nat) : Stop (items gap false xs ++ k) := by
  cases xs <;> cases gap <;> simp [items, comma, Stop]

theorem stop_fields (gap : Bool) (fs : Fields) (k : List Nat) :
    Stop (fields gap false fs ++ k) := by
  cases fs <;> cases gap <;> simp [fields, comma, Stop]

theorem open_item (gap first : Bool) (x : Data) (k : List Nat) :
    strip [93] ((if first then [] else comma gap) ++ (write gap x ++ k)) = none := by
  cases first
  · cases gap <;> simp [comma, strip]
  · obtain ⟨c, cs, h, hc, _⟩ := write_head gap x
    simp [h, strip, Ne.symm hc]

theorem open_field (gap first : Bool) (k : List Nat) :
    strip [125] ((if first then [] else comma gap) ++ 34 :: k) = none := by
  cases first <;> cases gap <;> simp [comma, strip]

mutual
theorem value_write (gap : Bool) (d : Data) (f : Nat) (k : List Nat)
    (hf : (write gap d).length ≤ f) (hk : Stop k) :
    value gap f (write gap d ++ k) = some (d, k) := by
  obtain ⟨c, cs, hc, -, -⟩ := write_head gap d
  match f with
  | 0 => simp [hc] at hf
  | f + 1 =>
    match d with
    | .word w =>
      have h := atom_word w k
      rw [write, quote, List.cons_append] at *
      simpa [value] using h
    | .int i =>
      have h := atom_number i hk
      rw [write] at *
      obtain ⟨c, cs, hi, h1, h2⟩ : ∃ c cs, number i = c :: cs ∧ c ≠ 91 ∧ c ≠ 123 := by
        cases i with
        | ofNat n =>
          obtain ⟨c, cs, hd, h48, h57⟩ := digits_head n
          exact ⟨c, cs, hd, by omega, by omega⟩
        | negSucc n => exact ⟨_, _, rfl, by decide, by decide⟩
      rw [hi, List.cons_append] at h ⊢
      simpa [value, h1, h2] using h
    | .bool b =>
      have h := atom_truth b k
      rw [write] at *
      cases b <;> simpa [value, truth] using h
    | .list xs =>
      rw [write] at *
      simp only [List.length_cons] at hf
      simp [value, elements_items gap true xs f k (by omega)]
    | .object fs =>
      rw [write] at *
      simp only [List.length_cons] at hf
      simp [value, members_fields gap true fs f k (by omega)]
theorem elements_items (gap first : Bool) (xs : Items) (f : Nat) (k : List Nat)
    (hf : (items gap first xs).length ≤ f) :
    elements gap first f (items gap first xs ++ k) = some (xs, k) := by
  match f, xs with
  | 0, .nil => simp [items] at hf
  | 0, .cons x xs =>
    obtain ⟨c, cs, hc, -, -⟩ := write_head gap x
    simp [items, hc] at hf
  | f + 1, .nil => simp [items, elements, strip]
  | f + 1, .cons x xs =>
    obtain ⟨c, cs, hc, -, -⟩ := write_head gap x
    have hl : 0 < (write gap x).length := by simp [hc]
    have hm : 0 < (items gap false xs).length := by cases xs <;> cases gap <;> simp [items, comma]
    simp only [items, List.length_append] at hf
    rw [items, List.append_assoc, List.append_assoc, elements, open_item]
    simp [strip_append, value_write gap x f _ (by omega) (stop_items gap xs k),
      elements_items gap false xs f k (by omega)]
theorem members_fields (gap first : Bool) (fs : Fields) (f : Nat) (k : List Nat)
    (hf : (fields gap first fs).length ≤ f) :
    members gap first f (fields gap first fs ++ k) = some (fs, k) := by
  match f, fs with
  | 0, .nil => simp [fields] at hf
  | 0, .cons n x fs => simp [fields, quote] at hf
  | f + 1, .nil => simp [fields, members, strip]
  | f + 1, .cons n x fs =>
    simp only [fields, quote, List.length_append, List.length_cons] at hf
    have hq := strip_append ((if first then [] else comma gap) ++ [34])
    simp only [List.append_assoc, List.singleton_append] at hq
    simp only [fields, quote, List.append_assoc, List.cons_append, List.nil_append, members,
      open_field, hq, string_escape, strip_append, Option.bind_eq_bind, Option.bind_some,
      value_write gap x f _ (by omega) (stop_fields gap fs k),
      members_fields gap false fs f k (by omega), Word.pack_bytes]
end

/-- A written text is read back as the same data. -/
theorem read_write (d : Data) (s : String) (h : codes s = write false d) : read s = some d := by
  have := value_write false d (write false d).length [] (Nat.le_refl _) trivial
  rw [List.append_nil] at this
  simp [read, h, this]

/-- Whatever is read is the text of what was understood. -/
theorem write_read {s : String} {d : Data} (h : read s = some d) : write false d = codes s := by
  unfold read at h
  split at h
  · split at h <;> simp_all
  · simp at h
end Json
end Problema
