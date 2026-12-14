import AllRare

/-!
# Exceptional cells in the nonagonal row

Seven local sign certificates refine two cells from modulus 144 to
modulus 288. Four other cells have no compatible destination under
the specified reflection. Four pairs of reflections remain.
-/

namespace Lifts.Pent.Rare

def leaf61_125 : ℕ := 0x12072f79d64480c616bd53e30a0145ac002452882024b04cb0192c9f53be9800007f6c0260436b77a23fb0143fe5f00260119f47e9280f800b07d83180000ce895d4c01c200017bfbd5439603a5b66fd0170d04b040a1d8cd8a2312d8e20012087dae1f6284b58747007f885ac56b71330e015f6cc4ef26720bd24f07f8ea77686920218155646c191657ba8f0506e8d282bffdeea1e03053fb1e6ae09d77042006678c71cfb67ac340720c2ed011180fb6f07f9061904af0899123907a70741070104830780ef14ffab11810a0509c2fb0118810316f040fb80f836fd810c41016b085916f9088f0870f4310137106901c9076ef470e630f586f52d07bcfcfef3e50614fbf30ee8ee4902a6f790f0d0f926f35901f8fad711c112290b82f4c10cf0fdd7014109e902bf03c1054102df0fc0fc1105ff03c117d106a6fe80ffacff270b40f23901f70f0111350a269
def leaf61_269 : ℕ := 0x2142f6f3371b830023124ac72dc8580d08d787e5464816419fc4ec801c86bfd7809ce8a20681ac74bdc5403888f991a01402085f3a362084eb0a4ed520700f90026495fd9a02045ba1dbc993c404bc1700b2a03dce3e67d5892b5b6b58954004bfdab29948b671c206f1d40478d33ea6007f8159f6a403963ce7f046e11dcc079c660aaacd0b8682e220114194f860ae3109a010b98114796e0e4d3c054186ed011180f1ef07f9061908ab089912390bf30741070108230780ef15036b11810a051282fb0118810096f040fb80f056fd810c41002aeec0fac0eedefa60f160f79af2e10f60f6f3075cffad06eef3590af8f6870b7d144d0f031540fd29132f06c0f7910497064116190a8efe80eb00fa3f0b4109010c76f1010cc0f4bf16210d211772fc7d084cfe66f7cd135cfc7e8
def leaf205_125 : ℕ := 0x9de1eac4204a00ec7887b3be0e1c1c00f4664ebd2660e1805d721fa7b8743d0380722af01f1eff056c7a3a007482e63ae736b0000063d1d102449c200077567e960390737d4febb7157e6a711200b64750df5b2501a04187ba1dbc993c404bc1700b2a03dce3e67d5892b5b6b58954004bfdab29948b671c206f1d40478d33ea6007f8159f6a4039637c7f12105f4b066a9ec36688ae980194194f860ae3109a010b98114796e0e4d3c054184ed011181042f07f9061907bb0899123910c2fb0118810f56f040fb80f5f6fd810c41078b11c0fe41065ef4c0fd30f90efec1187110d6eec0fac0f4defa60f160f31af2e10f610533075cffad0316f3590af902570b7d144d136b1540fd29072306c0f790fcff06411619127afe80eb00f07f0b4109010b56f1010cc1029f16210d2112f2fc7d084d044ef7cd135d0a468
def leaf205_269 : ℕ := 0x14d0d1ee7ba2dc9380173d8ed219a4280fe8002656c25456b454b865b0900c06011c1a229beb3100191367b7a885c30440701bec6ab234026705941101a6bcfcd3326c3de0e02ec2e6dc202a20d202003907031ef9fc052502ead56095050047ce00fde701052cf8a0478b0cc7323e35ac82003a1031da420ec07cc020259e423427d09b1e0297cf47983ccbc61a0942eedf96cbc630032044ed011180faaf07f906190bb708991239150f085916f918370870f430ff87106901c91086eec0fac0ec3efa60f160f04af2e10f60fea2f470e630e2d6f52d07bcfb72f3e50614f8eef0110150f227012113210eaaf0110150f1fb1540fd2911c306c0f791005f06411619159b1540f6610cf3084108c50e03014114750fab1540f6610cf2f9410000f99f0641176116768
def leaf141_141 : ℕ := 0x3598fbf95d60b5053c0a0a0b13d0c3f1996780fd47dde96498403eee688106f322b4daf38125add2010ca5ea036ba14501bd9340432d0a01469cbfbd7ed4bf0d03182aa0de1c14029045dca261c16f6fddbce883bbf4669e404c4105205454009cfc139bbcf2b8c5790016582224fb459315e20019e45e26a0edc03b14863479e960487005a7490022cbdc28684ce05a3188b6a8011e0b61adc0f57453c0719830ee8ee48fe8ef790f0d0f476f35901f8faaee9810000f50afe511291083f087106310743154108c10ea30840f4a8fe8b0141128909c3085916f90f670870f430fe67106901c908d6f470e630edb6f52d07bcfe8af3e50614fcf711c10d910f66fc41108d063af24104fcfbcb11c0fe4107bef4c0fd30f90efec118710b567
def leaf141_285 : ℕ := 0x8e7f07e9879047cc3c058955fe3bf7c32420800ec6dc4615d39e170e28007f4bdbac16dc91ae5d1200868eac46a48000dc68128acabb298009a0e01dd359d700b08c00566e9202fe7b0d61c5ac0e67c220404d848e687c70e688b8783428df349a21de84e012aef954505c973512ec81302a00ac62b9345b6c847782800a1cf378a647082a8e8f025dcdbb032714030d2bc5ad12f02b819e01bad18dd502e683408088b085916f913930870f431029f106901c9110b11c0fe41109ef4c0fd30f36efec118710ab70ee8ee490602f790f0d0f03ef35901f8f45b03c11ae910d6f04103f0f25b03c1085907e6eec11500f936f4c0f310ee8f03c1045105ef154108c1195f06c0ef20fe67064109210a8f03c0f6d0ff56f0410264f19b03c1174d0f2711c10d911846fc41108d045af24104fcf4ea8
def leaf285_141 : ℕ := 0x3b05d6995cba4bf92400250618b0b22c453cfe880a3f2a2101848ee414782a4cd2f701b613c7919101105c810ae01f925412782ca81dcaf7cb37a9a5000db16c9008c5318cd07f29f50b76ce739a0188cfa128acdf07402d308882a1f9d3347c630013c539302194b042aada226044635205ecda518dd00f329c011b26c26ad84cf5cd9cf0168f846be5a91258e6ce2603e6a181900f65eba1c030b0812f36c3399b0400710c303c11ae91c6af04103f0fc3303c108590a3303c11a411bdf06c0f790fb0712c101510a6f154108c113030390edd0efbaf6510290fdb2eec10e7105c6f4c0f3a0ee46fc410e710c8ae8bcf98cee42ff88f268f242f8e510950cdb0ee8ee48f5b2f790f0d0ecdef35901f8fbab16210d2117d2fc7d084d066af7cd135d0f32fb0112450fbb0840f4a8f8df11810ca5150e8

def zA : Zone := ⟨144,1,143⟩
def fA : Turn := ⟨4,⟨⟨-1,5,0⟩,⟨3,1,0⟩,⟨0,0,4⟩⟩,⟨⟨1,-36,0⟩,⟨1,108,0⟩,⟨143,0,144⟩⟩,36⟩
def gA : Turn := ⟨6,⟨⟨1,0,-5⟩,⟨0,6,0⟩,⟨-7,0,-1⟩⟩,⟨⟨-119,24,-120⟩,⟨1,0,0⟩,⟨-25,-168,-24⟩⟩,24⟩
theorem ruleA : Lock fA gA (-23) (1) (-1) := by decide +kernel

def zB : Zone := ⟨144,5,141⟩
def fB : Turn := ⟨8,⟨⟨7,5,0⟩,⟨3,-7,0⟩,⟨0,0,8⟩⟩,⟨⟨5,126,0⟩,⟨1,54,0⟩,⟨141,0,144⟩⟩,18⟩
def gB : Turn := ⟨12,⟨⟨7,10,-5⟩,⟨6,0,6⟩,⟨-7,14,5⟩⟩,⟨⟨-55,84,-60⟩,⟨73,72,72⟩,⟨57,-84,60⟩⟩,12⟩
theorem ruleB : Lock fB gB (53) (5) (-3) := by decide +kernel

def zC : Zone := ⟨288,285,285⟩
def fC : Turn := ⟨6,⟨⟨1,0,5⟩,⟨0,6,0⟩,⟨7,0,-1⟩⟩,⟨⟨285,48,240⟩,⟨1,0,0⟩,⟨285,336,-48⟩⟩,48⟩
def gC : Turn := ⟨16,⟨⟨11,-15,0⟩,⟨-9,-11,0⟩,⟨0,0,16⟩⟩,⟨⟨195,198,0⟩,⟨-161,-162,0⟩,⟨285,0,288⟩⟩,18⟩
theorem ruleC : Lock fC gC (-167) (-3) (-3) := by decide +kernel

def zD : Zone := ⟨144,141,143⟩
def fD : Turn := ⟨12,⟨⟨7,-10,5⟩,⟨-6,0,6⟩,⟨7,14,5⟩⟩,⟨⟨141,84,60⟩,⟨1,-72,72⟩,⟨143,84,60⟩⟩,12⟩
def gD : Turn := ⟨18,⟨⟨13,-5,10⟩,⟨-3,15,6⟩,⟨14,14,-10⟩⟩,⟨⟨181,104,80⟩,⟨25,-24,48⟩,⟨31,112,-80⟩⟩,8⟩
theorem ruleD : Lock fD gD (193) (-3) (-1) := by decide +kernel

def final11 := [zA,zB,zC]

def discard0 : Zone := ⟨144,1,71⟩
def skip0 : Turn := ⟨6,⟨⟨1,0,-5⟩,⟨0,6,0⟩,⟨-7,0,-1⟩⟩,⟨⟨-59,24,-120⟩,⟨1,0,0⟩,⟨-13,-168,-24⟩⟩,24⟩
def discard1 : Zone := ⟨144,73,71⟩
def skip1 : Turn := ⟨4,⟨⟨-1,5,0⟩,⟨3,1,0⟩,⟨0,0,4⟩⟩,⟨⟨-17,-36,0⟩,⟨55,108,0⟩,⟨71,0,144⟩⟩,36⟩
def discard2 : Zone := ⟨144,73,143⟩
def skip2 : Turn := ⟨4,⟨⟨-1,5,0⟩,⟨3,1,0⟩,⟨0,0,4⟩⟩,⟨⟨-17,-36,0⟩,⟨55,108,0⟩,⟨143,0,144⟩⟩,36⟩
def discard3 : Zone := ⟨144,141,57⟩
def skip3 : Turn := ⟨6,⟨⟨1,0,5⟩,⟨0,6,0⟩,⟨7,0,-1⟩⟩,⟨⟨71,24,120⟩,⟨1,0,0⟩,⟨155,168,-24⟩⟩,24⟩

def large := [zA,zB,zC,discard0,discard1,discard2,discard3]

theorem cut0 : directs skip0 discard0 large true=true := by decide +kernel
theorem cut1 : directs skip1 discard1 large true=true := by decide +kernel
theorem cut2 : directs skip2 discard2 large true=true := by decide +kernel
theorem cut3 : directs skip3 discard3 large true=true := by decide +kernel
theorem route_Af : directs fA zA final11 false=true := by decide +kernel
theorem route_Ag : directs gA zA final11 false=true := by decide +kernel
theorem route_Bf : directs fB zB final11 false=true := by decide +kernel
theorem route_Bg : directs gB zB final11 false=true := by decide +kernel
theorem route_Cf : directs fC zC final11 false=true := by decide +kernel
theorem route_Cg : directs gC zC final11 false=true := by decide +kernel
theorem route_Df1 : directs fD zD [zD] false=true := by decide +kernel
theorem route_Dg1 : directs gD zD [zD] false=true := by decide +kernel
theorem route_Af1 : directs fA zA [zA] false=true := by decide +kernel
theorem route_Ag1 : directs gA zA [zA] false=true := by decide +kernel

end Lifts.Pent.Rare

namespace Lifts.Pent.Rare

theorem avoids {n : ℕ} {t : V} {i j : ℕ} (a : Seed true n 11 t) (bad : ¬ Goal true n)
    (data : ℕ) (h : At t 288 i j) (cert : valid true 11 ⟨288,i,j,data⟩=true) : False := by
  obtain ⟨u,rfl⟩ := asFrame h
  have pt := a.scaled
  rw [← times_ev] at pt
  exact read_false pt bad cert (by simp)

theorem refine_pair {n : ℕ} {t : V} {i j : ℕ} (a : Seed true n 11 t) (h : At t 144 i j) :
    At t 288 i j ∨ At t 288 i (j+144) ∨ At t 288 (i+144) j ∨ At t 288 (i+144) (j+144) := by
  have odd := a.odd.2.1
  simp only [At,Int.ModEq,Nat.cast_add,Nat.cast_ofNat,add_mul] at h ⊢
  omega

theorem first11 {n : ℕ} (bad : ¬ Goal true n) : Family n 11 large := by
  intro t a
  obtain ⟨w,mem,fit⟩ := exclude (e:=b11) a bad check11
  change w ∈ ([(1,71),(1,143),(5,141),(61,125),(73,71),(73,143),(141,57),(141,141)] :
    List (ℕ × ℕ)) at mem
  change At t 144 w.1 w.2 at fit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨discard0,by decide,fit⟩
  · exact ⟨zA,by decide,fit⟩
  · exact ⟨zB,by decide,fit⟩
  · rcases refine_pair a fit with h|h|h|h
    · exact (avoids a bad leaf61_125 h (by decide +kernel)).elim
    · exact (avoids a bad leaf61_269 h (by decide +kernel)).elim
    · exact (avoids a bad leaf205_125 h (by decide +kernel)).elim
    · exact (avoids a bad leaf205_269 h (by decide +kernel)).elim
  · exact ⟨discard1,by decide,fit⟩
  · exact ⟨discard2,by decide,fit⟩
  · exact ⟨discard3,by decide,fit⟩
  · rcases refine_pair a fit with h|h|h|h
    · exact (avoids a bad leaf141_141 h (by decide +kernel)).elim
    · exact (avoids a bad leaf141_285 h (by decide +kernel)).elim
    · exact (avoids a bad leaf285_141 h (by decide +kernel)).elim
    · exact ⟨zC,by decide,h⟩

theorem last11 {n : ℕ} (bad : ¬ Goal true n) : Family n 11 final11 := by
  have g := first11 bad
  intro t a
  obtain ⟨w,hw,h⟩ := g t a
  simp only [large,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨zA,by decide,h⟩
  · exact ⟨zB,by decide,h⟩
  · exact ⟨zC,by decide,h⟩
  · have := (reflect _ cut0 g ⟨a,h⟩).1
    contradiction
  · have := (reflect _ cut1 g ⟨a,h⟩).1
    contradiction
  · have := (reflect _ cut2 g ⟨a,h⟩).1
    contradiction
  · have := (reflect _ cut3 g ⟨a,h⟩).1
    contradiction

theorem solve11 {n : ℕ} {t : V} (a : Seed true n 11 t) : Goal true n := by
  by_contra bad
  have g := last11 bad
  obtain ⟨w,hw,h⟩ := g t a
  simp only [final11,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · have k := fixed _ _ _ _ _ route_Af route_Ag g ruleA ⟨a,h⟩
    norm_num at k
    omega
  · have k := fixed _ _ _ _ _ route_Bf route_Bg g ruleB ⟨a,h⟩
    norm_num at k
    omega
  · have k := fixed _ _ _ _ _ route_Cf route_Cg g ruleC ⟨a,h⟩
    norm_num at k
    have e : n=51 := by omega
    subst n
    exact bad ⟨⟨3,-35,5⟩,⟨by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem solve17 {n : ℕ} {t : V} (a : Seed true n 17 t) : Goal true n := by
  by_contra bad
  have g : Family n 17 [zD] := by
    intro u s
    obtain ⟨w,m,h⟩ := exclude (e:=b17) s bad check17
    change w ∈ ([(141,143)] : List (ℕ × ℕ)) at m
    rw [List.mem_singleton] at m
    subst w
    exact ⟨zD,by simp,h⟩
  obtain ⟨u,hu,h⟩ := g t a
  rw [List.mem_singleton] at hu
  subst u
  have k := fixed _ _ _ _ _ route_Df1 route_Dg1 g ruleD ⟨a,h⟩
  norm_num at k
  omega

theorem solve29 {n : ℕ} {t : V} (a : Seed true n 29 t) : Goal true n := by
  by_contra bad
  have g : Family n 29 [zA] := by
    intro u s
    obtain ⟨w,m,h⟩ := exclude (e:=b29) s bad check29
    change w ∈ ([(1,143)] : List (ℕ × ℕ)) at m
    rw [List.mem_singleton] at m
    subst w
    exact ⟨zA,by simp,h⟩
  obtain ⟨u,hu,h⟩ := g t a
  rw [List.mem_singleton] at hu
  subst u
  have k := fixed _ _ _ _ _ route_Af1 route_Ag1 g ruleA ⟨a,h⟩
  norm_num at k
  omega

end Lifts.Pent.Rare
