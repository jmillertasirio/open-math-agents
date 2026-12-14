import Walk

/-!
# The three cones forced by a missing ordinary representation

The first two lemmas reproduce the projection from my earlier A240088
sieve. At a normalized point only the parity mark is needed.
-/

namespace TriCount

def radius (n : ℕ) := 12*n+2

def Filled (n : ℕ) :=
  ∃ x y z : ℤ, x^2+3*y^2+24*z^2 = 4*(6*(n:ℤ)+1) ∧ x%6=5 ∧ -1≤x

def Gap (n : ℕ) := ¬ Filled n

theorem mod4 (n : ℕ) : radius n%4=2 := by unfold radius; omega

theorem projected {n : ℕ} (g : Gap n) {a b c : ℤ} (ha : a%2=1) (hb : b%2=1) (hc : c%2=0)
    (h : a^2+b^2+c^2=2*(6*(n:ℤ)+1)) (he : (a-c)%3=1) (hs : (a+b+c)%3=0) :
    0 < a-c := by
  obtain ⟨w,hw⟩ := (show 6 ∣ a+b+c by omega)
  obtain ⟨v,hv⟩ := (show 3 ∣ a+c-2*b by omega)
  by_contra! hle
  apply g
  refine ⟨c-a,v,w,?_,by omega,by omega⟩
  apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
  linear_combination 6*h - (a+c-2*b+3*v)*hv - 2*(a+b+c+6*w)*hw

theorem positive {n : ℕ} (g : Gap n) {a b c : ℤ} (ha : a%2=1) (hb : b%2=1) (hc : c%2=0)
    (h : a^2+b^2+c^2=2*(6*(n:ℤ)+1)) (he : (a-c)%3=1) : 0 < a-c := by
  have hsq : 3 ∣ (a+b+c)*(a-b+c) := by
    obtain ⟨k,hk⟩ := (show 3 ∣ (a-c)-1 by omega)
    refine ⟨8*n-b^2+1-k*(a-c+1),?_⟩
    linear_combination 2*h - (a-c+1)*hk
  rcases (Int.prime_iff_natAbs_prime.mpr (by decide : (3:ℤ).natAbs.Prime)).dvd_or_dvd hsq with h₁|h₂
  · exact projected g ha hb hc h he (by omega)
  exact projected g ha (b:= -b) (by omega) hc (by rwa [neg_sq]) he (by omega)

def Cone (e : ℕ) (t : V) :=
  if e=0 then 0<t.x+t.z ∧ 0<t.x-t.z ∧ 0< -t.y+t.z ∧ 0< -t.y-t.z
  else if e=1 then 0<t.y-t.x ∧ 0<t.x+t.z ∧ 0<t.x-t.z
  else 0<t.y-t.x ∧ 0< -t.y+t.z ∧ 0< -t.y-t.z

variable {n e : ℕ} {t : V}

theorem confined (g : Gap n) (h : Point (radius n) t) (w : Mark e t) : Cone e t := by
  have a := h.a
  have b := h.b
  have c := h.c
  have v : t.x^2+t.y^2+t.z^2=2*(6*(n:ℤ)+1) := by
    have r := h.norm
    unfold Q radius at r
    omega
  have use (x y z : ℤ) (q : x^2+y^2+z^2=t.x^2+t.y^2+t.z^2)
      (u : x%2=1) (j : y%2=1) (k : z%2=0) (l : (x-z)%3=1) : 0<x-z :=
    positive g u j k (q.trans v) l
  unfold Cone
  unfold Mark at w
  by_cases e₀ : e=0
  · rw [if_pos e₀] at w ⊢
    have p := use t.x t.y (-t.z) (by ring) (by omega) (by omega) (by omega) (by omega)
    have q := use t.x t.y t.z rfl (by omega) (by omega) (by omega) (by omega)
    have r := use (-t.y) t.x (-t.z) (by ring) (by omega) (by omega) (by omega) (by omega)
    have s := use (-t.y) t.x t.z (by ring) (by omega) (by omega) (by omega) (by omega)
    omega
  rw [if_neg e₀] at w ⊢
  by_cases e₁ : e=1
  · rw [if_pos e₁] at w ⊢
    have p := use t.y t.z t.x (by ring) (by omega) (by omega) (by omega) (by omega)
    have q := use t.z t.y (-t.x) (by ring) (by omega) (by omega) (by omega) (by omega)
    have r := use (-t.z) t.y (-t.x) (by ring) (by omega) (by omega) (by omega) (by omega)
    omega
  rw [if_neg e₁] at w ⊢
  have p := use (-t.x) t.z (-t.y) (by ring) (by omega) (by omega) (by omega) (by omega)
  have q := use t.z t.x t.y (by ring) (by omega) (by omega) (by omega) (by omega)
  have r := use (-t.z) t.x t.y (by ring) (by omega) (by omega) (by omega) (by omega)
  omega

theorem ordered (h : Cone e t) : |t.z| < |t.x| ∧ |t.z| < |t.y| := by
  simp only [abs_eq_max_neg]
  unfold Cone at h
  split_ifs at h <;> omega

end TriCount
