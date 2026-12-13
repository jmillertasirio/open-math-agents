import SoundBound

namespace PentaBound

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem partPlus40 : Segment true 4 true 196 64000000 :=
  box (s:=true) (two:=true) (c:=4) (b:=0) (k:=7) (i:=4000)
    (x:=1557) (j:=900) (d:=1210580) (by decide +kernel)

theorem partPlus41 : Segment true 4 true 64000000 166306816 :=
  box (s:=true) (two:=true) (c:=4) (b:=3940) (k:=60) (i:=2508)
    (x:=2225) (j:=1286) (d:=2473497) (by decide +kernel)

theorem partPlus42 : Segment true 4 true 166306816 275161744 :=
  box (s:=true) (two:=true) (c:=4) (b:=6388) (k:=60) (i:=1906)
    (x:=2370) (j:=1369) (d:=2806405) (by decide +kernel)

theorem partPlus43 : Segment true 4 true 275161744 360848016 :=
  box (s:=true) (two:=true) (c:=4) (b:=8234) (k:=60) (i:=1264)
    (x:=2785) (j:=1609) (d:=3876706) (by decide +kernel)

theorem partPlus44 : Segment true 4 true 360848016 458645056 :=
  box (s:=true) (two:=true) (c:=4) (b:=9438) (k:=60) (i:=1270)
    (x:=2782) (j:=1607) (d:=3867198) (by decide +kernel)

theorem partPlus45 : Segment true 4 true 458645056 556582464 :=
  box (s:=true) (two:=true) (c:=4) (b:=10648) (k:=60) (i:=1148)
    (x:=2857) (j:=1651) (d:=4080058) (by decide +kernel)

theorem partPlus46 : Segment true 4 true 556582464 618218496 :=
  box (s:=true) (two:=true) (c:=4) (b:=11736) (k:=60) (i:=696)
    (x:=2923) (j:=1689) (d:=4271008) (by decide +kernel)

theorem partPlus47 : Segment true 4 true 618218496 676520100 :=
  box (s:=true) (two:=true) (c:=4) (b:=12372) (k:=60) (i:=633)
    (x:=3242) (j:=1873) (d:=5252734) (by decide +kernel)

theorem partPlus48 : Segment true 4 true 676520100 744962436 :=
  box (s:=true) (two:=true) (c:=4) (b:=12945) (k:=60) (i:=702)
    (x:=3183) (j:=1839) (d:=5064049) (by decide +kernel)

theorem partPlus49 : Segment true 4 true 744962436 772061796 :=
  box (s:=true) (two:=true) (c:=4) (b:=13587) (k:=60) (i:=306)
    (x:=3556) (j:=2054) (d:=6322209) (by decide +kernel)

theorem partPlus410 : Segment true 4 true 772061796 844716096 :=
  box (s:=true) (two:=true) (c:=4) (b:=13833) (k:=60) (i:=699)
    (x:=3186) (j:=1841) (d:=5073193) (by decide +kernel)

theorem partPlus411 : Segment true 4 true 844716096 889232400 :=
  box (s:=true) (two:=true) (c:=4) (b:=14472) (k:=60) (i:=438)
    (x:=3214) (j:=1857) (d:=5163642) (by decide +kernel)

theorem partPlus412 : Segment true 4 true 889232400 914699536 :=
  box (s:=true) (two:=true) (c:=4) (b:=14850) (k:=60) (i:=272)
    (x:=3593) (j:=2076) (d:=6452497) (by decide +kernel)

theorem partPlus413 : Segment true 4 true 914699536 971818276 :=
  box (s:=true) (two:=true) (c:=4) (b:=15062) (k:=60) (i:=525)
    (x:=3338) (j:=1929) (d:=5570871) (by decide +kernel)

theorem partPlus414 : Segment true 4 true 971818276 1000077376 :=
  box (s:=true) (two:=true) (c:=4) (b:=15527) (k:=60) (i:=285)
    (x:=3478) (j:=2009) (d:=6047630) (by decide +kernel)

theorem rangePlus4 : Segment true 4 true 196 1000077376 :=
  (join (join (join partPlus40 (join partPlus41 partPlus42)) (join (join partPlus43 partPlus44) (join partPlus45 partPlus46))) (join (join (join partPlus47 partPlus48) (join partPlus49 partPlus410)) (join (join partPlus411 partPlus412) (join partPlus413 partPlus414))))

end PentaBound
