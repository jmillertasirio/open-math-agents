import Mate
import Short
import Grid

/-!
# Applying the finite moves

All the matrices act with denominator 120. The even case tests half of
the last row, so the same input modulus controls the parity of the output.
-/

namespace Nona

theorem representation (n : ℕ) : ∃ t, Rep n t := by
  obtain ⟨a,ea,pa⟩ := diagonal n
  obtain ⟨u,i,j,k,h⟩ := shorten a
  have e := grid_get gridA h.li h.lj h.lk
  have f := h.natural (a:=7) (b:=7) (c:=1) ea
  simp only [one_mul] at f
  simp only [fromA,f,bne_self_eq_false,Bool.false_or,List.any_eq_true] at e
  obtain ⟨A,am,fo⟩ := e
  have g := List.all_eq_true.mp gram_first _ am
  simp only [integral,Bool.and_eq_true,decide_eq_true_eq] at fo
  obtain ⟨v,ev⟩ := h.out (A:=A) fo.1.1 fo.1.2 fo.2
  exact ⟨v,transfer g ((h.eq first).trans ea) (h.prim pa) ev⟩

def OddLast (n : ℕ) : Prop := ∃ t : V, Rep n t ∧ t.z%2 = 1

theorem even_case {n : ℕ} (fail : ¬ OddLast n) (t : V) (p : Rep n t) :
    t.z%12=0 ∧ ((t.x-2*t.y)%12=0 ∨ (t.x+2*t.y)%12=0) := by
  obtain ⟨u,i,j,k,h⟩ := shorten t
  have e := grid_get gridB h.li h.lj h.lk
  have f := h.natural (a:=21) (b:=35) (c:=15) ((eval_target _).trans p.norm)
  simp only [fromB,f,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at e
  have ci := h.ci
  have cj := h.cj
  have ck := h.ck
  unfold Int.ModEq at ci cj ck
  rcases e with (hz|⟨hz,hij⟩)|⟨A,am,fo⟩
  · exact (fail ⟨t,p,by rcases h.sz with r|r <;> omega⟩).elim
  · constructor
    · rcases h.sz with r|r <;> omega
    · rcases h.sx with hx|hx <;> rcases h.sy with hy|hy <;> omega
  · have g := List.all_eq_true.mp gram_even _ am
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    simp only [toOdd,integral,Bool.and_eq_true,decide_eq_true_eq] at fo
    obtain ⟨v,ev⟩ := h.out (A:=A) fo.1.1.1 fo.1.1.2 fo.1.2
    have norm : eval target u = 840*(n:ℤ)+599 := by
      rw [h.eq,eval_target,p.norm]
    have last : A.w.dot u = v.z*120 := congrArg V.z ev
    have dbl := congrArg (fun r => V.dot r u) g.2
    rw [dot_scale] at dbl
    have rem : (A.w.quot 2).dot u % 120 = 60 := Eq.trans (h.dot _) fo.2
    exact (fail ⟨v,transfer g.1 norm (h.prim p.prim) ev,by omega⟩).elim

end Nona
