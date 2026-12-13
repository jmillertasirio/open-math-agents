import Cut7
import Cut5
import Row7_3_3
import Row7_3_4
import Row7_3_5
import Row7_3_6
import Row7_3_7
import Row7_3_8
import Row7_3_9
import Row7_3_10
import Row7_3_11
import Row7_3_12
import Row7_3_13
import Row7_3_14
import Row7_3_15
import Row7_3_16
import Row7_3_17
import Row7_3_18
import Row7_3_19
import Row7_3_21
import Row7_3_22
import Row7_3_23
import Row7_3_24
import Row7_3_26
import Row7_3_27
import Row7_3_29
import Row7_3_30
import Row7_3_34
import Row7_3_35
import Row7_3_36
import Row7_3_37
import Row7_3_38
import Row7_3_40
import Row7_3_43
import Row7_4_4
import Row7_4_5
import Row7_4_6
import Row7_4_7
import Row7_4_8
import Row7_4_9
import Row7_4_10
import Row7_4_11
import Row7_4_13
import Row7_4_14
import Row7_4_17
import Row7_4_19
import Row7_4_20
import Row7_4_23
import Row7_4_26
import Row7_4_38
import Row7_5_6
import Row7_5_9
import Row7_6_7
import Row7_8_9
import Row5_3_3
import Row5_3_4
import Row5_3_5
import Row5_3_6
import Row5_3_7
import Row5_3_8
import Row5_3_9
import Row5_3_10
import Row5_3_11
import Row5_3_12
import Row5_3_13
import Row5_3_14
import Row5_3_15
import Row5_3_16
import Row5_3_17
import Row5_3_18
import Row5_3_19
import Row5_3_20
import Row5_3_22
import Row5_3_24
import Row5_3_25
import Row5_3_28
import Row5_3_29
import Row5_3_30
import Row5_3_32
import Row5_3_37
import Row5_3_57
import Row5_4_4
import Row5_4_5
import Row5_4_6
import Row5_4_7
import Row5_4_8
import Row5_4_9
import Row5_4_10
import Row5_4_11
import Row5_4_12
import Row5_4_13
import Row5_4_15
import Row5_4_16
import Row5_4_18
import Row5_4_20
import Row5_4_21
import Row5_4_22
import Row5_4_23
import Row5_4_24
import Row5_4_25
import Row5_4_27
import Row5_4_28
import Row5_4_31
import Row5_4_33
import Row5_4_34
import Row5_5_6
import Row5_5_7
import Row5_5_8
import Row5_5_9
import Row5_5_10
import Row5_5_11
import Row5_5_12
import Row5_5_20
import Row5_6_7
import Row5_6_8
import Row5_6_9
import Row5_6_10
import Row5_7_9
import Row5_7_11
import Row5_8_10
import Row5_9_11

/-!
# The exact candidate sets through one billion

No bound is imposed on j or k. The cutoff concerns how many values of
the represented integer are tested, with both endpoints included.
-/
namespace Mixed
open OeisA255916

def Full (m : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ s, ∀ n : ℕ, n ≤ 1000000000 → IsSumOfGmPjPk m n p.1 p.2

theorem singleton {m j k : ℕ}
    (hit : ∀ n : ℕ, n ≤ 1000000000 → IsSumOfGmPjPk m n j k) :
    Full m {(j,k)} := by
  intro p hp
  obtain rfl := Finset.mem_singleton.mp hp
  exact hit

theorem extend {m j k : ℕ} {s : Finset (ℕ × ℕ)}
    (hit : ∀ n : ℕ, n ≤ 1000000000 → IsSumOfGmPjPk m n j k) (rest : Full m s) :
    Full m (insert (j,k) s) := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl|h
  · exact hit
  · exact rest p h

def ExactAt (m : ℕ) (s : Finset (ℕ × ℕ)) (N : ℕ) : Prop :=
  ∀ j k : ℕ, 3 ≤ j → j ≤ k →
    ((∀ n : ℕ, n ≤ N → IsSumOfGmPjPk m n j k) ↔ (j,k) ∈ s)

namespace Cut7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem size : sunPolygonalPairsSet1.card = 44 ∧
    extraHeptagonalPairs.card = 8 ∧ candidates.card = 52 ∧
    Disjoint sunPolygonalPairsSet1 extraHeptagonalPairs := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem full : Full 7 candidates := by
  have eq : candidates = {
      (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),
      (3,11),(3,12),(3,13),(3,14),(3,15),(3,16),(3,17),(3,18),
      (3,19),(3,21),(3,22),(3,23),(3,24),(3,26),(3,27),(3,29),
      (3,30),(3,34),(3,35),(3,36),(3,37),(3,38),(3,40),(3,43),
      (4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),
      (4,13),(4,14),(4,17),(4,19),(4,20),(4,23),(4,26),(4,38),
      (5,6),(5,9),(6,7),(8,9)} := by decide +kernel
  rw [eq]
  apply extend Row7_3_3.billion
  apply extend Row7_3_4.billion
  apply extend Row7_3_5.billion
  apply extend Row7_3_6.billion
  apply extend Row7_3_7.billion
  apply extend Row7_3_8.billion
  apply extend Row7_3_9.billion
  apply extend Row7_3_10.billion
  apply extend Row7_3_11.billion
  apply extend Row7_3_12.billion
  apply extend Row7_3_13.billion
  apply extend Row7_3_14.billion
  apply extend Row7_3_15.billion
  apply extend Row7_3_16.billion
  apply extend Row7_3_17.billion
  apply extend Row7_3_18.billion
  apply extend Row7_3_19.billion
  apply extend Row7_3_21.billion
  apply extend Row7_3_22.billion
  apply extend Row7_3_23.billion
  apply extend Row7_3_24.billion
  apply extend Row7_3_26.billion
  apply extend Row7_3_27.billion
  apply extend Row7_3_29.billion
  apply extend Row7_3_30.billion
  apply extend Row7_3_34.billion
  apply extend Row7_3_35.billion
  apply extend Row7_3_36.billion
  apply extend Row7_3_37.billion
  apply extend Row7_3_38.billion
  apply extend Row7_3_40.billion
  apply extend Row7_3_43.billion
  apply extend Row7_4_4.billion
  apply extend Row7_4_5.billion
  apply extend Row7_4_6.billion
  apply extend Row7_4_7.billion
  apply extend Row7_4_8.billion
  apply extend Row7_4_9.billion
  apply extend Row7_4_10.billion
  apply extend Row7_4_11.billion
  apply extend Row7_4_13.billion
  apply extend Row7_4_14.billion
  apply extend Row7_4_17.billion
  apply extend Row7_4_19.billion
  apply extend Row7_4_20.billion
  apply extend Row7_4_23.billion
  apply extend Row7_4_26.billion
  apply extend Row7_4_38.billion
  apply extend Row7_5_6.billion
  apply extend Row7_5_9.billion
  apply extend Row7_6_7.billion
  exact singleton Row7_8_9.billion

theorem listed : Full 7 sunPolygonalPairsSet1 :=
  fun p hp => full p (Finset.mem_union.mpr (Or.inl hp))

theorem extra : Full 7 extraHeptagonalPairs :=
  fun p hp => full p (Finset.mem_union.mpr (Or.inr hp))

theorem obstruction {p : ℕ × ℕ} (hp : p ∈ extraHeptagonalPairs)
    {n : ℕ} (h : ¬ IsSumOfGmPjPk 7 n p.1 p.2) : 1000000000 < n :=
  lt_of_not_ge fun hn => h (extra p hp n hn)

theorem plateau {N : ℕ} (h : N ≤ 1000000000) :
    ExactAt 7 candidates N ↔ 1722 ≤ N := by
  constructor
  · intro he
    by_contra! hlt
    exact sharp.1 ((he 3 46 (by decide) (by decide)).mp
      (fun n hn => sharp.2.1 n (lt_of_le_of_lt hn hlt)))
  · intro hN j k hj hjk
    exact ⟨fun cover => necessary hj hjk (fun n hn => cover n (hn.trans hN)),
      fun hp n hn => full (j,k) hp n (hn.trans h)⟩

theorem billion : ExactAt 7 candidates 1000000000 :=
  (plateau le_rfl).mpr (by decide)

theorem gap {j k : ℕ} (hj : 3 ≤ j) (hjk : j ≤ k)
    (h : ∀ n : ℕ, n ≤ 1722 → IsSumOfGmPjPk 7 n j k) :
    ∀ n : ℕ, n ≤ 1000000000 → IsSumOfGmPjPk 7 n j k :=
  (billion j k hj hjk).mpr (necessary hj hjk h)

end Cut7

namespace Cut5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem size : sunPolygonalPairsSet2.card = 66 ∧
    extraPentagonalPairs.card = 1 ∧ candidates.card = 67 ∧
    Disjoint sunPolygonalPairsSet2 extraPentagonalPairs := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem full : Full 5 candidates := by
  have eq : candidates = {
      (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),
      (3,11),(3,12),(3,13),(3,14),(3,15),(3,16),(3,17),(3,18),
      (3,19),(3,20),(3,22),(3,24),(3,25),(3,28),(3,29),(3,30),
      (3,32),(3,37),(3,57),(4,4),(4,5),(4,6),(4,7),(4,8),
      (4,9),(4,10),(4,11),(4,12),(4,13),(4,15),(4,16),(4,18),
      (4,20),(4,21),(4,22),(4,23),(4,24),(4,25),(4,27),(4,28),
      (4,31),(4,33),(4,34),(5,6),(5,7),(5,8),(5,9),(5,10),
      (5,11),(5,12),(5,20),(6,7),(6,8),(6,9),(6,10),(7,9),
      (7,11),(8,10),(9,11)} := by decide +kernel
  rw [eq]
  apply extend Row5_3_3.billion
  apply extend Row5_3_4.billion
  apply extend Row5_3_5.billion
  apply extend Row5_3_6.billion
  apply extend Row5_3_7.billion
  apply extend Row5_3_8.billion
  apply extend Row5_3_9.billion
  apply extend Row5_3_10.billion
  apply extend Row5_3_11.billion
  apply extend Row5_3_12.billion
  apply extend Row5_3_13.billion
  apply extend Row5_3_14.billion
  apply extend Row5_3_15.billion
  apply extend Row5_3_16.billion
  apply extend Row5_3_17.billion
  apply extend Row5_3_18.billion
  apply extend Row5_3_19.billion
  apply extend Row5_3_20.billion
  apply extend Row5_3_22.billion
  apply extend Row5_3_24.billion
  apply extend Row5_3_25.billion
  apply extend Row5_3_28.billion
  apply extend Row5_3_29.billion
  apply extend Row5_3_30.billion
  apply extend Row5_3_32.billion
  apply extend Row5_3_37.billion
  apply extend Row5_3_57.billion
  apply extend Row5_4_4.billion
  apply extend Row5_4_5.billion
  apply extend Row5_4_6.billion
  apply extend Row5_4_7.billion
  apply extend Row5_4_8.billion
  apply extend Row5_4_9.billion
  apply extend Row5_4_10.billion
  apply extend Row5_4_11.billion
  apply extend Row5_4_12.billion
  apply extend Row5_4_13.billion
  apply extend Row5_4_15.billion
  apply extend Row5_4_16.billion
  apply extend Row5_4_18.billion
  apply extend Row5_4_20.billion
  apply extend Row5_4_21.billion
  apply extend Row5_4_22.billion
  apply extend Row5_4_23.billion
  apply extend Row5_4_24.billion
  apply extend Row5_4_25.billion
  apply extend Row5_4_27.billion
  apply extend Row5_4_28.billion
  apply extend Row5_4_31.billion
  apply extend Row5_4_33.billion
  apply extend Row5_4_34.billion
  apply extend Row5_5_6.billion
  apply extend Row5_5_7.billion
  apply extend Row5_5_8.billion
  apply extend Row5_5_9.billion
  apply extend Row5_5_10.billion
  apply extend Row5_5_11.billion
  apply extend Row5_5_12.billion
  apply extend Row5_5_20.billion
  apply extend Row5_6_7.billion
  apply extend Row5_6_8.billion
  apply extend Row5_6_9.billion
  apply extend Row5_6_10.billion
  apply extend Row5_7_9.billion
  apply extend Row5_7_11.billion
  apply extend Row5_8_10.billion
  exact singleton Row5_9_11.billion

theorem listed : Full 5 sunPolygonalPairsSet2 :=
  fun p hp => full p (Finset.mem_union.mpr (Or.inl hp))

theorem extra : Full 5 extraPentagonalPairs :=
  fun p hp => full p (Finset.mem_union.mpr (Or.inr hp))

theorem obstruction {p : ℕ × ℕ} (hp : p ∈ extraPentagonalPairs)
    {n : ℕ} (h : ¬ IsSumOfGmPjPk 5 n p.1 p.2) : 1000000000 < n :=
  lt_of_not_ge fun hn => h (extra p hp n hn)

theorem plateau {N : ℕ} (h : N ≤ 1000000000) :
    ExactAt 5 candidates N ↔ 923 ≤ N := by
  constructor
  · intro he
    by_contra! hlt
    exact sharp.1 ((he 3 39 (by decide) (by decide)).mp
      (fun n hn => sharp.2.1 n (lt_of_le_of_lt hn hlt)))
  · intro hN j k hj hjk
    exact ⟨fun cover => necessary hj hjk (fun n hn => cover n (hn.trans hN)),
      fun hp n hn => full (j,k) hp n (hn.trans h)⟩

theorem billion : ExactAt 5 candidates 1000000000 :=
  (plateau le_rfl).mpr (by decide)

theorem gap {j k : ℕ} (hj : 3 ≤ j) (hjk : j ≤ k)
    (h : ∀ n : ℕ, n ≤ 923 → IsSumOfGmPjPk 5 n j k) :
    ∀ n : ℕ, n ≤ 1000000000 → IsSumOfGmPjPk 5 n j k :=
  (billion j k hj hjk).mpr (necessary hj hjk h)

end Cut5

end Mixed
