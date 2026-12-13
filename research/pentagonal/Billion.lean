import RangeMinus
import RangePlus2
import RangePlus3
import RangePlus4
import OMAReductions.R_oeis_a254661_R2

namespace PentaBound

open OMA.S_oeis_a254661

theorem inside {x y z n : ℕ} (h : x*(x+1)/2+(2*y)^2+z*(3*z+1)/2=n) :
    (x,y,z) ∈ Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1) := by
  have hx : 2*x ≤ x*(x+1) := by cases x <;> nlinarith
  have hy : y ≤ (2*y)^2 := by nlinarith
  have hz : 2*z ≤ z*(3*z+1) := by cases z <;> nlinarith
  simp only [Finset.mem_product,Finset.mem_range]
  omega

theorem two_hits {n : ℕ} (h : Good true 4 true n) : 1 < a n := by
  simp only [Good,Hit,tri,pen,↓reduceIte] at h
  obtain ⟨i,j,hij,⟨x,z,h1⟩,u,w,h2⟩ := h
  have e : x*(x+1)/2+(2*i)^2+z*(3*z+1)/2=n := by
    rw [show (2*i)^2=4*i^2 by ring]; exact h1
  have f : u*(u+1)/2+(2*j)^2+w*(3*w+1)/2=n := by
    rw [show (2*j)^2=4*j^2 by ring]; exact h2
  unfold a
  apply Finset.one_lt_card.mpr
  refine ⟨(x,i,z),Finset.mem_filter.mpr ⟨inside e,e⟩,
    (u,j,w),Finset.mem_filter.mpr ⟨inside f,f⟩,?_⟩
  intro eq
  exact hij.ne (congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) eq)

theorem distinct {n : ℕ} (h : 196 ≤ n) (k : n ≤ 10^9) : 1 < a n :=
  two_hits (rangePlus4 n h (by omega))

theorem exact_count {n : ℕ} (h : n ≤ 10^9) : 0 < a n ∧
    (a n = 1 ↔ n ∈ ({0,1,2,4,9,11,13,20,35,69,75,188} : Finset ℕ)) := by
  by_cases hn : n < 196
  · exact OMA.R_oeis_a254661_R2.cert ⟨n,by omega⟩
  · have hu := distinct (by omega) h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega

theorem ordinary {n : ℕ} (h : n ≤ 10^9) :
    ∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k-1)/2=n := by
  have ok := rangeMinus n (Nat.zero_le n) (by omega)
  simp only [Good,Hit,tri,pen,Bool.false_eq_true,↓reduceIte] at ok
  obtain ⟨j,t,k,he⟩ := ok
  exact ⟨t,j,k,by rw [show (2*j)^2=4*j^2 by ring];exact he⟩

theorem other_coefficients {n : ℕ} (h : n ≤ 10^9) :
    ∀ c ∈ ({2,3} : Finset ℕ), ∃ x y z : ℕ,
      n=x*(x+1)/2+c*y^2+z*(3*z+1)/2 := by
  intro c hc
  have ok : Good true c false n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact rangePlus2 n (Nat.zero_le n) (by omega)
    · exact rangePlus3 n (Nat.zero_le n) (by omega)
  simp only [Good,Hit,tri,pen,Bool.false_eq_true,↓reduceIte] at ok
  obtain ⟨y,x,z,he⟩ := ok
  exact ⟨x,y,z,he.symm⟩

theorem billion : ∀ n : ℕ, n ≤ 10^9 →
    (∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k-1)/2=n) ∧
      (0 < a n ∧ (a n=1 ↔ n ∈ ({0,1,2,4,9,11,13,20,35,69,75,188} : Finset ℕ))) ∧
      ∀ c ∈ ({2,3} : Finset ℕ), ∃ x y z : ℕ, n=x*(x+1)/2+c*y^2+z*(3*z+1)/2 := by
  intro n h
  exact ⟨ordinary h,exact_count h,other_coefficients h⟩

end PentaBound
