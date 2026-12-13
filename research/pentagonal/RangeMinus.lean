import SoundBound

namespace PentaBound

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem partMinus0 : Segment false 4 false 0 64000000 :=
  box (s:=false) (two:=false) (c:=4) (b:=0) (k:=0) (i:=4000)
    (x:=1417) (j:=819) (d:=1002757) (by decide +kernel)

theorem partMinus1 : Segment false 4 false 64000000 252174400 :=
  box (s:=false) (two:=false) (c:=4) (b:=3940) (k:=60) (i:=4000)
    (x:=2197) (j:=1270) (d:=2411987) (by decide +kernel)

theorem partMinus2 : Segment false 4 false 252174400 491065600 :=
  box (s:=false) (two:=false) (c:=4) (b:=7880) (k:=60) (i:=3200)
    (x:=2572) (j:=1486) (d:=3307026) (by decide +kernel)

theorem partMinus3 : Segment false 4 false 491065600 696432100 :=
  box (s:=false) (two:=false) (c:=4) (b:=11020) (k:=60) (i:=2175)
    (x:=2874) (j:=1661) (d:=4129537) (by decide +kernel)

theorem partMinus4 : Segment false 4 false 696432100 841812196 :=
  box (s:=false) (two:=false) (c:=4) (b:=13135) (k:=60) (i:=1372)
    (x:=3180) (j:=1837) (d:=5054427) (by decide +kernel)

theorem partMinus5 : Segment false 4 false 841812196 1000077376 :=
  box (s:=false) (two:=false) (c:=4) (b:=14447) (k:=60) (i:=1365)
    (x:=3180) (j:=1837) (d:=5055997) (by decide +kernel)

theorem rangeMinus : Segment false 4 false 0 1000077376 :=
  (join (join partMinus0 (join partMinus1 partMinus2)) (join partMinus3 (join partMinus4 partMinus5)))

end PentaBound
