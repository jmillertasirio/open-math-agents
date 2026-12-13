import SoundBound

namespace PentaBound

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem partPlus20 : Segment true 2 false 0 32000000 :=
  box (s:=true) (two:=false) (c:=2) (b:=0) (k:=0) (i:=4000)
    (x:=946) (j:=547) (d:=446921) (by decide +kernel)

theorem partPlus21 : Segment true 2 false 32000000 126087200 :=
  box (s:=true) (two:=false) (c:=2) (b:=3940) (k:=60) (i:=4000)
    (x:=1372) (j:=793) (d:=940236) (by decide +kernel)

theorem partPlus22 : Segment true 2 false 126087200 282268800 :=
  box (s:=true) (two:=false) (c:=2) (b:=7880) (k:=60) (i:=4000)
    (x:=1892) (j:=1094) (d:=1789179) (by decide +kernel)

theorem partPlus23 : Segment true 2 false 282268800 500544800 :=
  box (s:=true) (two:=false) (c:=2) (b:=11820) (k:=60) (i:=4000)
    (x:=2078) (j:=1201) (d:=2158946) (by decide +kernel)

theorem partPlus24 : Segment true 2 false 500544800 780915200 :=
  box (s:=true) (two:=false) (c:=2) (b:=15760) (k:=60) (i:=4000)
    (x:=2377) (j:=1374) (d:=2824405) (by decide +kernel)

theorem partPlus25 : Segment true 2 false 780915200 1000028642 :=
  box (s:=true) (two:=false) (c:=2) (b:=19700) (k:=60) (i:=2661)
    (x:=2593) (j:=1499) (d:=3361658) (by decide +kernel)

theorem rangePlus2 : Segment true 2 false 0 1000028642 :=
  (join (join partPlus20 (join partPlus21 partPlus22)) (join partPlus23 (join partPlus24 partPlus25)))

end PentaBound
