import SquareSeed

/-!
# The integral binary form perpendicular to a column of norm p²

The cross product is chosen exactly, including its content. After
normalizing by 35 the perpendicular form has determinant 2 p².
A Gram determinant in three variables rules out both diagonal terms
being divisible by p.
-/

namespace Oct.Shift.Lattice.Similitude

theorem cross_pair (n : V) (h : n.x≠0) : ∃ r s : V, r.cross s=n := by
  let g : ℤ := n.x.gcd n.y
  let u := n.x.gcdA n.y
  let w := n.x.gcdB n.y
  obtain ⟨a,ha⟩ : g∣n.x := Int.gcd_dvd_left _ _
  obtain ⟨b,hb⟩ : g∣n.y := Int.gcd_dvd_right _ _
  have hg : g≠0 := fun e => h (by simp [ha,e])
  have t : a*u+b*w=1 := by
    apply mul_left_cancel₀ hg
    have e : g=n.x*u+n.y*w := Int.gcd_eq_gcd_ab _ _
    linear_combination -e-u*ha-w*hb
  refine ⟨⟨-b,a,0⟩,⟨-u*n.z,-w*n.z,g⟩,?_⟩
  apply V.ext <;> simp only [V.cross]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination n.z*t

theorem perpendicular {r s v : V} (h : r.cross s=normal v) :
    polar v r=0 ∧ polar v s=0 := by
  rw [linear,linear,←h]
  constructor <;> simp only [V.cross,V.dot] <;> ring

theorem content {r v : V} {p : ℤ} (c : IsCoprime p 140)
    (e : K v=p^2) (d : polar v r=0) : 35∣K r := by
  have hc := c.of_isCoprime_of_dvd_right (by decide : (35:ℤ)∣140)
  have f : IsCoprime (35:ℤ) 4 := Int.isCoprime_iff_nat_coprime.mpr (by decide)
  have h : 35∣2*r.x+r.y := by
    apply (f.mul_right (hc.symm.pow_right (n:=2))).dvd_of_dvd_mul_left
    refine ⟨(2*r.x+r.y)*(v.y^2+8*v.z^2)-(2*v.x+v.y)*(v.y*r.y+8*v.z*r.z),?_⟩
    rw [linear] at d
    simp only [K,normal,V.dot] at e d
    linear_combination 2*(2*v.x+v.y)*d - 4*(2*r.x+r.y)*e
  obtain ⟨a,ha⟩ := h
  apply f.dvd_of_dvd_mul_left
  refine ⟨(2*r.x+r.y)*a+r.y^2+8*r.z^2,?_⟩
  unfold K
  linear_combination (2*r.x+r.y)*ha

def dual (u : V) : ℤ := 2520*u.x^2-280*u.x*u.y+280*u.y^2+35*u.z^2

theorem area (r s : V) :
    4*K r*K s-(polar r s)^2=dual (r.cross s) := by
  rw [linear]
  simp only [K,normal,V.dot,V.cross,dual]
  ring

theorem dual_normal (v : V) : dual (normal v)=9800*K v := by
  simp only [dual,normal,K]
  ring

theorem form {r s v : V} {p : ℤ} (c : IsCoprime p 140)
    (e : K v=p^2) (h : r.cross s=normal v) :
    ∃ a b f : ℤ, K r=35*a ∧ polar r s=70*b ∧ K s=35*f ∧ b^2+2*p^2=a*f := by
  obtain ⟨u,w⟩ := perpendicular h
  obtain ⟨a,ha⟩ := content c e u
  obtain ⟨f,hf⟩ := content c e w
  have t := area r s
  rw [ha,hf,h,dual_normal,e] at t
  obtain ⟨b,hb⟩ : 70∣polar r s := by
    apply (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
    refine ⟨a*f-2*p^2,?_⟩
    linear_combination -t
  rw [hb] at t
  exact ⟨a,b,f,ha,hb,hf,by linarith only [t]⟩

set_option maxHeartbeats 1000000 in
theorem volume (r s t : V) :
    4900*((r.cross s).dot t)^2 =
    2*K r*(4*K s*K t-(polar s t)^2) +
      2*polar r s*(polar s t*polar r t-polar r s*K t) -
      2*K s*(polar r t)^2 := by
  simp only [linear,K,normal,V.dot,V.cross]
  ring

theorem isotropic {r s : V} {p : ℤ} (hp : Prime p) (c : IsCoprime p 140)
    (a : p∣K r) (b : p∣polar r s) (d : p∣K s) : (r.cross s).divides p := by
  have hc : IsCoprime p 4900 := c.pow_right.of_isCoprime_of_dvd_right
    (by decide : (4900:ℤ)∣140^2)
  have g (t : V) : p∣(r.cross s).dot t := by
    apply hp.dvd_of_dvd_pow (n:=2)
    apply hc.dvd_of_dvd_mul_left
    rw [volume]
    exact dvd_sub (dvd_add
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right a _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right b _) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
  exact ⟨by simpa [V.dot] using g ⟨1,0,0⟩,by simpa [V.dot] using g ⟨0,1,0⟩,
    by simpa [V.dot] using g ⟨0,0,1⟩⟩

theorem swap (v w : V) : polar v w=polar w v := by
  simp only [linear,normal,V.dot]
  ring

theorem start {v : V} {p : ℤ} (hp : Prime p) (c : IsCoprime p 140)
    (e : K v=p^2) (o : v.y%2=1) :
    ∃ (r s : V) (a b f : ℤ), polar v r=0 ∧ polar v s=0 ∧
      K r=35*a ∧ polar r s=70*b ∧ K s=35*f ∧ b^2+2*p^2=a*f ∧ ¬p∣a := by
  obtain ⟨r,s,h⟩ := cross_pair (normal v) (by simp only [normal];omega)
  obtain ⟨a,b,f,ha,hb,hf,t⟩ := form c e h
  obtain ⟨u,w⟩ := perpendicular h
  by_cases q : p∣a
  · have g : ¬p∣f := by
      intro l
      have j : p∣b := by
        apply hp.dvd_of_dvd_pow (n:=2)
        rw [show b^2=a*f-2*p^2 by linarith]
        exact dvd_sub (dvd_mul_of_dvd_left q _)
          (dvd_mul_of_dvd_right (dvd_pow_self p (by decide)) _)
      apply primitive hp.ne_zero c e o
      rw [←h]
      exact isotropic hp c (ha ▸ dvd_mul_of_dvd_right q _)
        (hb ▸ dvd_mul_of_dvd_right j _) (hf ▸ dvd_mul_of_dvd_right l _)
    exact ⟨s,r,f,b,a,w,u,hf,(swap s r).trans hb,ha,by rw [mul_comm f];exact t,g⟩
  exact ⟨r,s,a,b,f,u,w,ha,hb,hf,t,q⟩

end Oct.Shift.Lattice.Similitude
