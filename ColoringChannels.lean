module

public import ColoringChannels.Statement
public import ColoringChannels.Foundation
public import ColoringChannels.T4Regime1
public import ColoringChannels.T4Regime2Data
public import ColoringChannels.T4Regime2Cert
public import ColoringChannels.ColoringTelescoping
public import ColoringChannels.KappaBounds
public import ColoringChannels.UniformPaths
public import ColoringChannels.LocalOptAndBlocks
public import ColoringChannels.Master

/-!
# ColoringChannels

Thin zero-declaration root barrel importing all 10 acyclic Lean 4.36.0 `module`-header
declaration modules for *Extremal Capacity of Coloring Channels: Full Resolution of the
t = 4 Sunflower Conjecture, Fixed-c Asymptotic Optimality via Coloring-Telescoping
Split-Shearer, and Exact Uniform-Path Spectral Theory*.
All proof-free definitions and top-level `: Prop` specifications live in
`ColoringChannels/Statement.lean`, and all top-level proofs are assembled in
`ColoringChannels/Master.lean` (`coloringChannels_all_main_specs`).
-/
