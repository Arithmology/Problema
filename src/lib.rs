//! Generate and independently certify mathematical problems.
//! All public release paths replay proofs in Lean and Nanoda.
#![forbid(unsafe_code)]
mod arithmetic;
mod coordinate;
mod counting;
mod diagnostics;
mod distribution;
mod estimation;
pub mod family;
mod fractions;
mod fragments;
mod generate;
mod generating;
mod inference;
pub mod language;
mod limits;
mod linear;
mod logic;
mod matrices;
mod model;
mod moments;
mod polynomial;
mod probability;
mod ratios;
mod recurrence;
mod reference;
pub mod reformulation;
mod regression;
mod replay;
pub mod standard;
mod summation;
mod systems;
mod topology;
mod unions;
mod verify;
mod wire;

pub use diagnostics::{audit, compare};
pub use serde_json::Value;
pub use verify::{Check, Judgment, Outcome, generate, verify};
pub use wire::{parse_json, read};

use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Value as V, json as j};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
use std::path::Path;
use wire::*;

#[cfg(test)]
mod tests;
