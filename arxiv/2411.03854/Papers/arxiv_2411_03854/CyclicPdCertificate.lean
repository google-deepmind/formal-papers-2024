/-
Copyright (c) 2026 Pietro Bogani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Integer certificate for the cyclic pd-tiling counterexample

The sites and covering certificate come from Pietro Bogani's AI-assisted formalization
of the sixty-interval counterexample, `WeakTiling.problem_4_2.lean`, hour 10. The
numerator here uses gcd with 1800 on the whole cyclic group. The Lean adaptation was
generated with OpenAI Codex.
-/

namespace Papers.arxiv_2411_03854.CyclicPdCounterexample

def sites : List Nat :=
  [0, 1, 40, 90, 109, 130, 157, 200, 205, 253, 290, 301, 360, 400, 409, 450, 457, 490, 505, 553,
   560, 601, 650, 709, 720, 757, 760, 805, 810, 850, 853, 901, 920, 1009, 1010, 1057, 1080,
   1105, 1120, 1153, 1170, 1201, 1210, 1280, 1309, 1357, 1370, 1405, 1440, 1453, 1480,
   1501, 1530, 1570, 1609, 1640, 1657, 1705, 1730, 1753]

def numeratorByGcd (d : Nat) : Nat :=
  if d = 2 ∨ d = 4 ∨ d = 8 then 10
  else if d = 6 ∨ d = 18 then 8
  else if d = 30 ∨ d = 150 then 12
  else if d = 60 ∨ d = 120 then 45
  else if d = 180 then 60
  else if d = 1800 then 240
  else 0

def numerator (z : Nat) : Nat := numeratorByGcd (Nat.gcd z 1800)

def coveringRow (x : Nat) : Nat :=
  (sites.map fun a => numerator ((x + 1800 - a) % 1800)).sum

theorem numeratorAtZero : numerator 0 = 240 := by decide

theorem sitesNodup : sites.Nodup := by decide

theorem sitesLength : sites.length = 60 := by decide

theorem sitesBounded (a : Nat) (ha : a ∈ sites) : a < 1800 := by
  have h : sites.all (fun z => decide (z < 1800)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem allCoveringRows :
    ((List.range 1800).all (fun x => coveringRow x == 240)) = true := by decide +kernel

theorem coveringRowEq (x : Nat) (hx : x < 1800) : coveringRow x = 240 :=
  beq_iff_eq.mp (List.all_eq_true.mp allCoveringRows x (List.mem_range.mpr hx))

end Papers.arxiv_2411_03854.CyclicPdCounterexample
