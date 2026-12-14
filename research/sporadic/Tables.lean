import Segment01
import Segment02
import Segment03
import Segment04
import Segment05
import Segment06
import Segment07
import Segment08
import Segment09
import Segment10
import Segment11
import Segment12
import Segment13
import Segment14
import Segment15
import Segment16
import Segment17

namespace HexMix.Signs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
theorem certified : Impossible := by
  intro n bad
  have ok28 : Valid n 864 mask28 := stage28 bad (empty n 144)
  have ok56 : Valid n 864 mask56 := stage56 bad ok28
  have ok84 : Valid n 864 mask84 := stage84 bad ok56
  have ok112 : Valid n 864 mask112 := stage112 bad ok84
  have ok140 : Valid n 864 mask140 := stage140 bad ok112
  have ok168 : Valid n 864 mask168 := stage168 bad ok140
  have ok196 : Valid n 864 mask196 := stage196 bad ok168
  have ok224 : Valid n 1728 mask224 := stage224 bad ok196
  have ok252 : Valid n 1728 mask252 := stage252 bad ok224
  have ok280 : Valid n 1728 mask280 := stage280 bad ok252
  have ok308 : Valid n 1728 mask308 := stage308 bad ok280
  have ok336 : Valid n 1728 mask336 := stage336 bad ok308
  have ok364 : Valid n 1728 mask364 := stage364 bad ok336
  have ok392 : Valid n 1728 mask392 := stage392 bad ok364
  have ok398 : Valid n 1728 mask398 := stage398 bad ok392
  have ok404 : Valid n 1728 mask404 := stage404 bad ok398
  have ok410 : Valid n 1728 mask410 := stage410 bad ok404
  exact finish (bits := mask410) (by decide +kernel) ok410

end HexMix.Signs
