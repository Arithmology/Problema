//! Generate and independently certify mathematical problems.
//! All public release paths replay proofs in Lean and Nanoda.
#![forbid(unsafe_code)]
mod arithmetic;
pub mod collatz;
pub mod compression;
pub mod dependencies;
mod diagnostics;
pub mod family;
mod fractions;
mod fragments;
mod generate;
pub mod language;
mod limits;
mod linear;
mod logic;
mod manifest;
mod model;
mod moments;
pub mod orbits;
mod probability;
mod ratios;
mod reference;
pub mod reformulation;
mod regression;
mod replay;
pub mod standard;
mod systems;
mod unions;
mod verify;
mod wire;

// Finite rational families registered in fragments.rs.
mod approach;
mod compactness;
mod components;
mod conjectures;
mod continuity;
mod convergence;
mod coordinate;
mod counting;
mod derivatives;
mod distribution;
mod divisors;
mod equations;
mod estimation;
mod extensions;
mod factors;
mod finitegroups;
mod generating;
mod homeomorphism;
mod induction;
mod inference;
mod integrals;
mod linsolve;
mod matrices;
mod measure;
mod nonlinear;
mod ode;
mod pde;
mod piecewise;
mod plane;
mod polynomial;
mod polyroots;
mod polysys;
mod projections;
mod quantified;
mod radicals;
mod recurrence;
mod regions;
mod rings;
mod rotations;
mod signs;
mod solids;
mod spectrum;
mod subspaces;
mod summation;
mod symmetry;
mod topology;
mod triangles;
mod trigpoly;

pub use diagnostics::{audit, compare};
pub use manifest::{manifest, manifest_answer, manifest_parts, manifest_parts_answer};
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
