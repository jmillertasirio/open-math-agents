import Small

/-!
# The first nine representation counts

Rows are indexed by the exact count. The empty row at zero is included
in the finite check. All entries were enumerated from the definition.
-/

namespace Multiplicity

def row : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | 2 => [3,18]
  | 3 => [1,2,4,8,9,13,14,35,98,168]
  | 4 => [5,6,7,21,25,30,34,39,43,48,63,78]
  | 5 => [10,11,12,17,20,23,28,33,69,193,203,230,243]
  | 6 => [19,24,32,44,53,55,74,90,111,130]
  | 7 => [15,16,27,29,40,46,56,60,62,68,73,84,85,95,108,113,123,135,139,163,165,273,553]
  | 8 => [22,26,42,45,47,49,59,65,83,88,89,93,112,119,125,134,140,144,186,205,233,244,320,405,455]
  | 9 => [31,36,38,41,50,52,58,100,109,124,160,214,249,308,358,515]
  | _ => []

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
theorem finite_table : ∀ n : Fin 961, ∀ k : Fin 10,
    (exactAt n.val=k.val ↔ n.val∈row k.val) := by
  decide +kernel

theorem first_counts (n k : ℕ) (hn : n≤960) (hk : k≤9) :
    OeisA240088.a n=k ↔ n∈row k := by
  rw [read_count hn]
  exact finite_table ⟨n,by omega⟩ ⟨k,by omega⟩

theorem not_in {n k : ℕ} (hn : 960<n) (hk : k≤9) : n∉row k := by
  have e : ∀ i : Fin 10, (row i.val).all (fun x => decide (x≤960))=true := by
    decide +kernel
  have v : (row k).all (fun x => decide (x≤960))=true := e ⟨k,by omega⟩
  intro p
  exact (not_le_of_gt hn) (of_decide_eq_true (List.all_eq_true.mp v n p))

end Multiplicity
