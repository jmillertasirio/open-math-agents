import SoundBound

namespace PentaBound

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem partPlus30 : Segment true 3 false 0 48000000 :=
  box (s:=true) (two:=false) (c:=3) (b:=0) (k:=0) (i:=4000)
    (x:=1217) (j:=704) (d:=740361) (by decide +kernel)

theorem partPlus31 : Segment true 3 false 48000000 189130800 :=
  box (s:=true) (two:=false) (c:=3) (b:=3940) (k:=60) (i:=4000)
    (x:=1819) (j:=1052) (d:=1653823) (by decide +kernel)

theorem partPlus32 : Segment true 3 false 189130800 423403200 :=
  box (s:=true) (two:=false) (c:=3) (b:=7880) (k:=60) (i:=4000)
    (x:=2256) (j:=1304) (d:=2544028) (by decide +kernel)

theorem partPlus33 : Segment true 3 false 423403200 687023067 :=
  box (s:=true) (two:=false) (c:=3) (b:=11820) (k:=60) (i:=3313)
    (x:=2543) (j:=1470) (d:=3233349) (by decide +kernel)

theorem partPlus34 : Segment true 3 false 687023067 897973803 :=
  box (s:=true) (two:=false) (c:=3) (b:=15073) (k:=60) (i:=2228)
    (x:=2857) (j:=1650) (d:=4078406) (by decide +kernel)

theorem partPlus35 : Segment true 3 false 897973803 1000063692 :=
  box (s:=true) (two:=false) (c:=3) (b:=17241) (k:=60) (i:=1017)
    (x:=3001) (j:=1734) (d:=4500678) (by decide +kernel)

theorem rangePlus3 : Segment true 3 false 0 1000063692 :=
  (join (join partPlus30 (join partPlus31 partPlus32)) (join partPlus33 (join partPlus34 partPlus35)))

end PentaBound
