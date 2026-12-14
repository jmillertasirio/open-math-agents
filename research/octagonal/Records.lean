import Window

/-! Exact witnesses and last possible indices at selected record inputs. -/

namespace Oct.Shift.Records
open Nat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem high9 : scan 631658981498 8 9 424755 68 8190 := by decide +kernel

theorem last9 :
    (polygonalNumber 9 424822 ≤ 631658981498 ∧ 631658981498 < polygonalNumber 9 424823) ∧
    (generalizedPolygonalNumber 7 8022 + polygonalNumber 8 3800 + polygonalNumber 9 424754 =
      631658981498) ∧
    (∀ z : ℤ, ∀ x y : ℕ, generalizedPolygonalNumber 7 z +
      polygonalNumber 8 x + polygonalNumber 9 y=631658981498 → y≤424754) := by
  exact ⟨by decide +kernel,by decide +kernel,fun _ _ _ e => Nat.le_of_lt_succ (exclude high9 e)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem high8 : scan 78806331399 9 8 162000 77 4619 := by decide +kernel

theorem last8 :
    (polygonalNumber 8 162076 ≤ 78806331399 ∧ 78806331399 < polygonalNumber 8 162077) ∧
    (generalizedPolygonalNumber 7 (-2636) + polygonalNumber 8 161999 +
      polygonalNumber 9 4080 = 78806331399) ∧
    (∀ z : ℤ, ∀ x y : ℕ, generalizedPolygonalNumber 7 z +
      polygonalNumber 8 x + polygonalNumber 9 y=78806331399 → x≤161999) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro z x y e
  exact Nat.le_of_lt_succ (exclude high8 (z:=z) (x:=y) (y:=x) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem high9_71 : scan 2950087374127 8 9 918016 71 12287 := by decide +kernel

theorem last9_71 :
    (polygonalNumber 9 918086 ≤ 2950087374127 ∧ 2950087374127 < polygonalNumber 9 918087) ∧
    (generalizedPolygonalNumber 7 11014 + polygonalNumber 8 7212 + polygonalNumber 9 918015 =
      2950087374127) ∧
    (∀ z : ℤ, ∀ x y : ℕ, generalizedPolygonalNumber 7 z +
      polygonalNumber 8 x + polygonalNumber 9 y = 2950087374127 → y ≤ 918015) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro z x y e
  exact Nat.le_of_lt_succ (exclude high9_71 e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem high9_79 : scan 6125403148616 8 9 1322841 79 15572 := by decide +kernel

theorem last9_79 :
    (polygonalNumber 9 1322919 ≤ 6125403148616 ∧ 6125403148616 < polygonalNumber 9 1322920) ∧
    (generalizedPolygonalNumber 7 (-13560) + polygonalNumber 8 9608 + polygonalNumber 9 1322840 =
      6125403148616) ∧
    (∀ z : ℤ, ∀ x y : ℕ, generalizedPolygonalNumber 7 z +
      polygonalNumber 8 x + polygonalNumber 9 y = 6125403148616 → y ≤ 1322840) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro z x y e
  exact Nat.le_of_lt_succ (exclude high9_79 e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem high8_82 : scan 1410376285637 9 8 685576 82 9774 := by decide +kernel

theorem last8_82 :
    (polygonalNumber 8 685657 ≤ 1410376285637 ∧ 1410376285637 < polygonalNumber 8 685658) ∧
    (generalizedPolygonalNumber 7 10381 + polygonalNumber 8 685575 + polygonalNumber 9 4441 =
      1410376285637) ∧
    (∀ z : ℤ, ∀ x y : ℕ, generalizedPolygonalNumber 7 z +
      polygonalNumber 8 x + polygonalNumber 9 y = 1410376285637 → x ≤ 685575) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro z x y e
  exact Nat.le_of_lt_succ (exclude high8_82 (z := z) (x := y) (y := x) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem high8_86 : scan 8065834900373 9 8 1639613 86 15546 := by decide +kernel

theorem last8_86 :
    (polygonalNumber 8 1639698 ≤ 8065834900373 ∧ 8065834900373 < polygonalNumber 8 1639699) ∧
    (generalizedPolygonalNumber 7 7581 + polygonalNumber 8 1639612 + polygonalNumber 9 14263 =
      8065834900373) ∧
    (∀ z : ℤ, ∀ x y : ℕ, generalizedPolygonalNumber 7 z +
      polygonalNumber 8 x + polygonalNumber 9 y = 8065834900373 → x ≤ 1639612) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro z x y e
  exact Nat.le_of_lt_succ (exclude high8_86 (z := z) (x := y) (y := x) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem high8_87 : scan 8748783558002 9 8 1707620 87 15936 := by decide +kernel

theorem last8_87 :
    (polygonalNumber 8 1707706 ≤ 8748783558002 ∧ 8748783558002 < polygonalNumber 8 1707707) ∧
    (generalizedPolygonalNumber 7 18052 + polygonalNumber 8 1707619 + polygonalNumber 9 4910 =
      8748783558002) ∧
    (∀ z : ℤ, ∀ x y : ℕ, generalizedPolygonalNumber 7 z +
      polygonalNumber 8 x + polygonalNumber 9 y = 8748783558002 → x ≤ 1707619) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro z x y e
  exact Nat.le_of_lt_succ (exclude high8_87 (z := z) (x := y) (y := x) (by omega))

end Oct.Shift.Records
