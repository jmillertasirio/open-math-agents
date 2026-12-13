import Project

/-! An integral similitude from the hexagonal companion to the diagonal form. -/

namespace ElevenThree

set_option maxHeartbeats 850000 in
theorem binaryGram {x y z a b c d e f j p : ℤ}
    (hp : p%2=1) (hp' : ¬11 ∣ p)
    (hw : 11*(x^2+y^2)+3*z^2=p^2)
    (he : x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)=1)
    (hj : 11*(x*d+y*e)+3*z*f=p*j) :
    ∃ r A B C : ℤ, 11*(x*a+y*b)+3*z*c=r ∧
      p^2*(11*(a^2+b^2)+3*c^2)-r^2=11*A ∧
      11*(d^2+e^2)+3*f^2-j^2=11*B ∧
      p*(11*(a*d+b*e)+3*c*f)-r*j=11*C ∧
      0<A ∧ 2 ∣ A ∧ 2 ∣ B ∧ A*B-C^2=3 := by
  let r := 11*(x*a+y*b)+3*z*c
  let U := 11*(a^2+b^2)+3*c^2
  let V := 11*(d^2+e^2)+3*f^2
  let W := 11*(a*d+b*e)+3*c*f
  have ht : (p^2*U-r^2)*(V-j^2)-(p*W-r*j)^2=363 := by
    unfold r U V W
    linear_combination -((11*(a^2+b^2)+3*c^2)*(11*(d^2+e^2)+3*f^2)-
        (11*(a*d+b*e)+3*c*f)^2)*hw +
      ((11*(x*d+y*e)+3*z*f+p*j)*(11*(a^2+b^2)+3*c^2)-
        2*(11*(a*d+b*e)+3*c*f)*(11*(x*a+y*b)+3*z*c))*hj +
      363*(x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)+1)*he
  obtain ⟨A,hA,hA₀,hA₂⟩ := project (a:=p*a) (b:=p*b) (c:=p*c) (j:=r)
    hp hp' hw (by unfold r;ring)
  rw [show 11*((p*a)^2+(p*b)^2)+3*(p*c)^2=p^2*U by unfold U;ring] at hA
  obtain ⟨B,hB,-,hB₂⟩ := project hp hp' hw hj
  change V-j^2=11*B at hB
  rw [hA,hB] at ht
  have h₁ : Prime (11:ℤ) := by norm_num
  have hd : (11:ℤ) ∣ (p*W-r*j)^2 := ⟨11*A*B-33,by linarith⟩
  obtain ⟨C,hC⟩ := h₁.dvd_of_dvd_pow hd
  rw [hC] at ht
  have hg : A*B-C^2=3 := by linarith
  refine ⟨r,A,B,C,rfl,hA,hB,hC,?_,hA₂,hB₂,hg⟩
  by_contra! h
  rw [show A=0 by omega] at hg
  nlinarith [sq_nonneg C]

theorem recombine {x y z a b c d e f j p r A B C s t i k l : ℤ}
    (hw : 11*(x^2+y^2)+3*z^2=p^2)
    (hr : 11*(x*a+y*b)+3*z*c=r)
    (hj : 11*(x*d+y*e)+3*z*f=p*j)
    (hA : p^2*(11*(a^2+b^2)+3*c^2)-r^2=11*A)
    (hB : 11*(d^2+e^2)+3*f^2-j^2=11*B)
    (hC : p*(11*(a*d+b*e)+3*c*f)-r*j=11*C)
    (hs : A*s^2+2*C*s*t+B*t^2=2*(i^2+i*k+k^2)) :
    ∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=p^2*((l+r*s+j*t)^2+22*(i^2+i*k+k^2)) := by
  refine ⟨l*x+p*(p*a*s+d*t), l*y+p*(p*b*s+e*t),l*z+p*(p*c*s+f*t),?_⟩
  linear_combination l^2*hw+2*l*p^2*s*hr+2*l*p*t*hj+
    p^2*s^2*hA+p^2*t^2*hB+2*p^2*s*t*hC+11*p^2*hs

/-- A primitive representation of p² gives a map of multiplier p² for
every value of the companion. Orthogonal projection in the chosen basis
leaves an even binary form of determinant three after rescaling. -/
theorem neighbor {p : ℕ} (hp : p.Prime) (ho : p%2=1) (hn : ¬11 ∣ p)
    {x y z : ℤ} (hw : 11*(x^2+y^2)+3*z^2=(p:ℤ)^2) (h : primitive x y z)
    (i k q : ℤ) :
    ∃ u v w : ℤ, 11*(u^2+v^2)+3*w^2=(p:ℤ)^2*(q^2+22*(i^2+i*k+k^2)) := by
  have ho' : (p:ℤ)%2=1 := by omega
  have hx := (oddTriple ho' hw).1
  obtain ⟨a,b,c,d,e,f,j,he,hj⟩ := chooseBasis hp (by omega : x≠0) h
  obtain ⟨r,A,B,C,hr,hA,hB,hC,ha,ha',hb,hg⟩ := binaryGram ho' (by omega) hw he hj
  obtain ⟨s,t,hs⟩ := binary _ A B C ha ha' hb hg le_rfl i k
  have hv := recombine (l:=q-r*s-j*t) hw hr hj hA hB hC hs
  rwa [show q-r*s-j*t+r*s+j*t=q by ring] at hv

end ElevenThree
