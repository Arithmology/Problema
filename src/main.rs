#![forbid(unsafe_code)]
use anyhow::{Context, Result, ensure};
use clap::{Parser, Subcommand};
use problema::{
    Check, Judgment, family, language, read,
    standard::{self, Mode},
};
use serde_json::json;
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Parser)]
#[command(
    version,
    about = "Generate, solve and certify mathematical problems using Lean and Nanoda"
)]
struct Cli {
    #[command(subcommand)]
    command: Action,
}
#[derive(Subcommand)]
enum Action {
    /// Export a mathematical declaration without solving or certifying it.
    Manifest {
        file: PathBuf,
        /// Expand a family into one standalone JSON document per line.
        #[arg(long)]
        family: bool,
        /// Select a single question (such as all) and vary the family's only parameter.
        #[arg(long, requires = "count", conflicts_with_all = ["family", "formula", "answer"])]
        series: Option<String>,
        /// Number of consecutive parameter values to stream.
        #[arg(long, requires = "series")]
        count: Option<u64>,
        /// First parameter value in a series (default 1).
        #[arg(long, requires = "series", allow_negative_numbers = true)]
        start: Option<i128>,
        /// Declare the problem constructed from a counting formula.
        #[arg(long, conflicts_with = "family")]
        formula: bool,
        /// Emit exhaustive parts as JSONL. With --answer, decode ordered
        /// JSONL records containing each manifest and its verified answer.
        #[arg(long, conflicts_with_all = ["family","formula","series"])]
        parts: bool,
        /// Decode a verified Nietslov answer field for this concrete question.
        #[arg(long, conflicts_with_all = ["family","formula"])]
        answer: Option<PathBuf>,
    },
    /// Produce a verified answer or a checked refutation.
    Generate {
        problem: PathBuf,
        #[arg(long)]
        require_coverage: bool,
    },
    /// Construct and certify a problem from a counting formula.
    Synthesize { formula: PathBuf },
    /// Compare certified solution strategies. Include diagram search with --baseline.
    Reformulate {
        problem: PathBuf,
        #[arg(long, default_value_t = 1)]
        runs: usize,
        #[arg(long)]
        baseline: bool,
    },
    /// Check a submission against an independently supplied problem.
    Verify {
        problem: PathBuf,
        bundle: Option<PathBuf>,
        /// all, fidelity, coverage, coherence or validity
        #[arg(long, default_value = "all")]
        only: Judgment,
        #[arg(long)]
        intent: Option<PathBuf>,
        #[arg(long)]
        require_coverage: bool,
        #[arg(long)]
        emit: Option<PathBuf>,
    },
    /// Render a controlled statement, or parse one back to JSON.
    Language {
        file: PathBuf,
        #[arg(long)]
        parse: bool,
    },
    /// Check branch reachability and optional named probes.
    Cover {
        problem: PathBuf,
        #[arg(long)]
        probes: Option<PathBuf>,
        #[arg(long)]
        require_all: bool,
        #[arg(long)]
        emit: Option<PathBuf>,
    },
    /// Certify a distinguishing assignment for two readings.
    Compare {
        left: PathBuf,
        right: PathBuf,
        #[arg(long)]
        emit: Option<PathBuf>,
    },
    /// Certify every row of a grid, or prove a family for all integers.
    Family {
        template: PathBuf,
        #[arg(long)]
        symbolic: bool,
        /// Replay this symbolic report before releasing results.
        #[arg(long)]
        check: Option<PathBuf>,
        #[arg(long, requires = "symbolic")]
        emit: Option<PathBuf>,
        #[arg(long, conflicts_with = "symbolic")]
        require_coverage: bool,
    },
    /// Prove shared continuation counts and recover optimal original paths.
    Compress {
        request: PathBuf,
        #[arg(long)]
        check: Option<PathBuf>,
        #[arg(long)]
        emit: Option<PathBuf>,
    },
    /// Design histories, completions and exact two-sided step budgets.
    History {
        request: PathBuf,
        #[arg(long)]
        check: Option<PathBuf>,
        #[arg(long)]
        emit: Option<PathBuf>,
    },
    /// Generate matched problems, exact boundaries and transfer certificates.
    Relate {
        request: PathBuf,
        #[arg(long)]
        check: Option<PathBuf>,
        #[arg(long)]
        emit: Option<PathBuf>,
    },
    /// Synthesize inductive invariants, repetition proofs or delayed descents.
    Orbits {
        request: PathBuf,
        #[arg(long)]
        check: Option<PathBuf>,
        #[arg(long)]
        emit: Option<PathBuf>,
    },
    /// Discover and certify reductions to smaller instances of a recurrence.
    Dependencies {
        request: PathBuf,
        /// Replay the checked parent and emit a request per surviving class.
        #[arg(long, requires = "check", conflicts_with = "emit")]
        next: Option<u32>,
        #[arg(long)]
        check: Option<PathBuf>,
        #[arg(long)]
        emit: Option<PathBuf>,
    },
    /// Certify a Collatz descent partition or a uniform exception bound.
    Collatz {
        request: PathBuf,
        /// Recheck a report against the independently supplied request.
        #[arg(long)]
        check: Option<PathBuf>,
        /// Write the checked Lean source to a new file.
        #[arg(long)]
        emit: Option<PathBuf>,
    },
    /// Replay the coverage standard and check or publish the register.
    Measure {
        #[arg(long, group = "mode")]
        check: bool,
        #[arg(long, group = "mode")]
        write: bool,
        #[arg(long, group = "mode")]
        json: bool,
        #[arg(long)]
        summary: Option<PathBuf>,
    },
}
fn run(cmd: Action) -> Result<bool> {
    match cmd {
        Action::Manifest {
            file,
            family,
            series,
            count,
            start,
            formula,
            parts,
            answer,
        } => {
            let input = read(file)?;
            if parts {
                if let Some(path) = answer {
                    use std::io::Read;
                    let mut data = String::new();
                    const MAX: usize = 4 * 1024 * 1024;
                    std::fs::File::open(path)?
                        .take(MAX as u64 + 1)
                        .read_to_string(&mut data)?;
                    ensure!(data.len() <= MAX, "answer records exceed 4 MiB");
                    let records = data
                        .lines()
                        .map(problema::parse_json)
                        .collect::<Result<Vec<_>>>()?;
                    println!("{}", problema::manifest_parts_answer(&input, &records)?);
                } else {
                    for doc in problema::manifest_parts(&input)? {
                        println!("{doc}");
                    }
                }
            } else if let Some(path) = answer {
                println!("{}", problema::manifest_answer(&input, &read(path)?)?);
            } else if let (Some(ask), Some(n)) = (series, count) {
                for grid in family::series(&input, &ask, start.unwrap_or(1), n)? {
                    for document in family::manifests(&grid)? {
                        println!("{document}");
                    }
                }
            } else if family {
                for document in family::manifests(&input)? {
                    println!("{document}");
                }
            } else if formula {
                println!("{}", problema::reformulation::manifest(&input)?);
            } else {
                println!("{}", problema::manifest(&input)?);
            }
        }
        Action::Synthesize { formula } => {
            let result = problema::reformulation::synthesize(&read(formula)?)?;
            println!("{}", result.certificate);
            eprintln!("{}", result.status);
        }
        Action::Reformulate {
            problem,
            runs,
            baseline,
        } => {
            println!(
                "{}",
                problema::reformulation::compare(&read(problem)?, runs, baseline)?
            );
        }
        Action::Generate {
            problem,
            require_coverage,
        } => {
            let p = read(problem)?;
            let result = problema::generate(&p, require_coverage)?;
            if p.get("domains").is_some()
                || p.get("integers").is_some()
                || p.get("booleans").is_some()
                || p.get("sets").is_some()
            {
                println!("{}", result.certificate);
            } else {
                let pretty = serde_json::to_string_pretty(&result.certificate)?;
                if pretty.len() < 65536 {
                    println!("{pretty}");
                } else {
                    println!("{}", result.certificate);
                }
            }
            eprintln!("{}", result.status);
            return Ok(result.refuted());
        }
        Action::Verify {
            problem,
            bundle,
            only,
            intent,
            require_coverage,
            emit,
        } => {
            let p = read(problem)?;
            ensure!(
                bundle.is_some() || matches!(only, Judgment::Coverage | Judgment::Fidelity),
                "missing submission"
            );
            let mut b = bundle
                .map(read)
                .transpose()?
                .unwrap_or_else(|| json!({"problem":p}));
            if let Some(path) = intent {
                ensure!(
                    !matches!(only, Judgment::Validity | Judgment::Coherence),
                    "intent requires fidelity"
                );
                let wording = language::read_text(&path)?;
                ensure!(
                    b.is_object() && b.get("fidelity").is_none_or(|v| v == &wording),
                    "submission disagrees with supplied intent"
                );
                b["fidelity"] = json!(wording);
            }
            let checked = problema::verify(
                &p,
                &b,
                Check {
                    only,
                    require_coverage,
                    emit: emit.as_deref(),
                },
            )?;
            println!("{}", checked.status);
            return Ok(checked.refuted());
        }
        Action::Language { file, parse } => {
            if parse {
                println!("{}", language::parse(&language::read_text(&file)?)?);
            } else {
                println!("{}", language::render(&read(file)?)?);
            }
        }
        Action::Cover {
            problem,
            probes,
            require_all,
            emit,
        } => {
            let probes = probes.map(read).transpose()?;
            println!(
                "{}",
                problema::audit(
                    &read(problem)?,
                    probes.as_ref(),
                    require_all,
                    emit.as_deref()
                )?
            );
        }
        Action::Compare { left, right, emit } => {
            let result = problema::compare(&read(left)?, &read(right)?, emit.as_deref())?;
            println!("{}", serde_json::to_string_pretty(&result)?);
        }
        Action::Family {
            template,
            symbolic,
            check,
            emit,
            require_coverage,
        } => {
            let f = read(template)?;
            let expected = check.map(read).transpose()?;
            if symbolic {
                println!("{}", family::prove(&f, expected.as_ref(), emit.as_deref())?);
                // Lean reads the texts of concrete questions only.
                eprintln!(
                    "UNPROVED wording: Lean reads the texts of each instance, not the template"
                );
            } else {
                for r in family::certify(&f, expected.as_ref(), require_coverage)? {
                    println!("{r}");
                }
            }
        }
        Action::Compress {
            request,
            check,
            emit,
        } => {
            let expected = check.map(read).transpose()?;
            println!(
                "{}",
                problema::compression::certify(
                    &read(request)?,
                    expected.as_ref(),
                    emit.as_deref()
                )?
            );
        }
        Action::History {
            request,
            check,
            emit,
        } => {
            let expected = check.map(read).transpose()?;
            println!(
                "{}",
                problema::history::certify(&read(request)?, expected.as_ref(), emit.as_deref())?
            );
        }
        Action::Relate {
            request,
            check,
            emit,
        } => {
            let expected = check.map(read).transpose()?;
            println!(
                "{}",
                problema::relate::certify(&read(request)?, expected.as_ref(), emit.as_deref())?
            );
        }
        Action::Orbits {
            request,
            check,
            emit,
        } => {
            let expected = check.map(read).transpose()?;
            println!(
                "{}",
                problema::orbits::certify(&read(request)?, expected.as_ref(), emit.as_deref())?
            );
        }
        Action::Dependencies {
            request,
            check,
            emit,
            next,
        } => {
            let request = read(request)?;
            let expected = check.map(read).transpose()?;
            if let Some(depth) = next {
                for child in problema::dependencies::followups(
                    &request,
                    expected.as_ref().context("missing parent")?,
                    depth,
                )? {
                    println!("{child}");
                }
            } else {
                println!(
                    "{}",
                    problema::dependencies::certify(&request, expected.as_ref(), emit.as_deref())?
                );
            }
        }
        Action::Collatz {
            request,
            check,
            emit,
        } => {
            let expected = check.map(read).transpose()?;
            println!(
                "{}",
                problema::collatz::certify(&read(request)?, expected.as_ref(), emit.as_deref())?
            );
        }
        Action::Measure {
            check,
            write,
            json,
            summary,
        } => {
            let mode = if check {
                Mode::Check
            } else if write {
                Mode::Write
            } else if json {
                Mode::Json
            } else {
                Mode::Show
            };
            standard::run(mode, summary.as_deref())?;
        }
    }
    Ok(false)
}
fn main() -> ExitCode {
    let cli = match Cli::try_parse() {
        Ok(c) => c,
        Err(e) => {
            let _ = e.print();
            return if e.use_stderr() {
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            };
        }
    };
    let label = match &cli.command {
        Action::Manifest { .. } => "manifest export failed",
        Action::Compare { .. } => "inconclusive",
        Action::Measure { .. } => "coverage check failed",
        _ => "unverified",
    };
    match run(cli.command) {
        Ok(false) => ExitCode::SUCCESS,
        Ok(true) => ExitCode::from(2),
        Err(e) => {
            eprintln!("{label}: {e:#}");
            ExitCode::FAILURE
        }
    }
}
