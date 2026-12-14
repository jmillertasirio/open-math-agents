import Bands

/-! Finite sieve for eligible integers congruent to 79 modulo 210. -/

namespace Oct.Shift.Sweep.B79

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem expand : run front 210 79 =
    [79,60139,150229,240319,300379,330409,360439,450529,480559,32419,122509,182569,212599,242629,332719,362749,392779,452839,43969,104029,134059,164089,254179,284209,314239,374299,464389,16249,46279,136369,166399,196429,256489,346579,436669,496729,20869,110959,201049,261109,291139,321169,411259,441289,471319,83239,143299,173329,203359,293449,323479,353509,413569,503659,25489,55519,85549,175639,205669,235699,295759,385849,475939,60979,151069,211129,241159,271189,361279,391309,421339,481399,5539,35569,125659,155689,185719,245779,335869,425959,486019,7849,37879,67909,127969,218059,308149,368209,398239,428269,49429,139519,229609,289669,319699,349729,439819,469849,499879,21709,111799,171859,201889,231919,322009,352039,382069,442129,86389,116419,146449,206509,296599,386689,446749,476779,506809,28639,88699,178789,268879,328939,358969,388999,479089,509119,5749,35779,95839,185929,276019,336079,366109,396139,486229,68119,158209,218269,248299,278329,368419,398449,428479,488539,12679,42709,132799,162829,192859,252919,343009,433099,493159,14989,45019,75049,135109,225199,315289,375349,405379,435409,17299,107389,197479,257539,287569,317599,407689,437719,467749,21919,51949,81979,172069,202099,232129,292189,382279,472369,54259,84289,114319,174379,264469,354559,414619,444649,474679,61399,91429,121459,181519,271609,361699,421759,451789,481819,3649,63709,153799,243889,303949,333979,364009,454099,484129,8269,68329,98359,128389,218479,248509,278539,338599,428689,10579,100669,130699,160729,220789,310879,400969,461029,491059,22129,52159,82189,142249,232339,322429,382489,412519,442549,24439,114529,204619,264679,294709,324739,414829,444859,474889,29059,59089,89119,179209,209239,239269,299329,389419,479509,61819,121879,151909,181939,272029,302059,332089,392149,482239,4069,34099,64129,154219,184249,214279,274339,364429,454519,36409,66439,96469,156529,246619,336709,396769,426799,456829,10999,101089,161149,191179,221209,311299,341329,371359,431419,43339,73369,103399,193489,223519,253549,313609,403699,493789,24859,114949,144979,175009,235069,325159,415249,475309,505339,27169,57199,117259,207349,297439,357499,387529,417559,507649,11209,41239,71269,161359,191389,221419,281479,371569,461659,43549,73579,103609,163669,253759,343849,403909,433939,463969,18139,108229,168289,198319,228349,318439,348469,378499,438559,50479,80509,110539,200629,230659,260689,320749,410839,500929,82819,112849,142879,202939,293029,383119,443179,473209,503239,57409,147499,207559,237589,267619,357709,387739,417769,477829,29689,89749,119779,149809,239899,269929,299959,360019,450109] := by decide +kernel

theorem scan79 : batch 79 = true := by decide +kernel
theorem scan60139 : batch 60139 = true := by decide +kernel
theorem scan150229 : batch 150229 = true := by decide +kernel
theorem scan240319 : batch 240319 = true := by decide +kernel
theorem scan300379 : batch 300379 = true := by decide +kernel
theorem scan330409 : batch 330409 = true := by decide +kernel
theorem scan360439 : batch 360439 = true := by decide +kernel
theorem scan450529 : batch 450529 = true := by decide +kernel
theorem scan480559 : batch 480559 = true := by decide +kernel
theorem scan32419 : batch 32419 = true := by decide +kernel
theorem scan122509 : batch 122509 = true := by decide +kernel
theorem scan182569 : batch 182569 = true := by decide +kernel
theorem scan212599 : batch 212599 = true := by decide +kernel
theorem scan242629 : batch 242629 = true := by decide +kernel
theorem scan332719 : batch 332719 = true := by decide +kernel
theorem scan362749 : batch 362749 = true := by decide +kernel
theorem scan392779 : batch 392779 = true := by decide +kernel
theorem scan452839 : batch 452839 = true := by decide +kernel
theorem scan43969 : batch 43969 = true := by decide +kernel
theorem scan104029 : batch 104029 = true := by decide +kernel
theorem scan134059 : batch 134059 = true := by decide +kernel
theorem scan164089 : batch 164089 = true := by decide +kernel
theorem scan254179 : batch 254179 = true := by decide +kernel
theorem scan284209 : batch 284209 = true := by decide +kernel
theorem scan314239 : batch 314239 = true := by decide +kernel
theorem scan374299 : batch 374299 = true := by decide +kernel
theorem scan464389 : batch 464389 = true := by decide +kernel
theorem scan16249 : batch 16249 = true := by decide +kernel
theorem scan46279 : batch 46279 = true := by decide +kernel
theorem scan136369 : batch 136369 = true := by decide +kernel
theorem scan166399 : batch 166399 = true := by decide +kernel
theorem scan196429 : batch 196429 = true := by decide +kernel
theorem scan256489 : batch 256489 = true := by decide +kernel
theorem scan346579 : batch 346579 = true := by decide +kernel
theorem scan436669 : batch 436669 = true := by decide +kernel
theorem scan496729 : batch 496729 = true := by decide +kernel
theorem scan20869 : batch 20869 = true := by decide +kernel
theorem scan110959 : batch 110959 = true := by decide +kernel
theorem scan201049 : batch 201049 = true := by decide +kernel
theorem scan261109 : batch 261109 = true := by decide +kernel
theorem scan291139 : batch 291139 = true := by decide +kernel
theorem scan321169 : batch 321169 = true := by decide +kernel
theorem scan411259 : batch 411259 = true := by decide +kernel
theorem scan441289 : batch 441289 = true := by decide +kernel
theorem scan471319 : batch 471319 = true := by decide +kernel
theorem scan83239 : batch 83239 = true := by decide +kernel
theorem scan143299 : batch 143299 = true := by decide +kernel
theorem scan173329 : batch 173329 = true := by decide +kernel
theorem scan203359 : batch 203359 = true := by decide +kernel
theorem scan293449 : batch 293449 = true := by decide +kernel
theorem scan323479 : batch 323479 = true := by decide +kernel
theorem scan353509 : batch 353509 = true := by decide +kernel
theorem scan413569 : batch 413569 = true := by decide +kernel
theorem scan503659 : batch 503659 = true := by decide +kernel
theorem scan25489 : batch 25489 = true := by decide +kernel
theorem scan55519 : batch 55519 = true := by decide +kernel
theorem scan85549 : batch 85549 = true := by decide +kernel
theorem scan175639 : batch 175639 = true := by decide +kernel
theorem scan205669 : batch 205669 = true := by decide +kernel
theorem scan235699 : batch 235699 = true := by decide +kernel
theorem scan295759 : batch 295759 = true := by decide +kernel
theorem scan385849 : batch 385849 = true := by decide +kernel
theorem scan475939 : batch 475939 = true := by decide +kernel
theorem scan60979 : batch 60979 = true := by decide +kernel
theorem scan151069 : batch 151069 = true := by decide +kernel
theorem scan211129 : batch 211129 = true := by decide +kernel
theorem scan241159 : batch 241159 = true := by decide +kernel
theorem scan271189 : batch 271189 = true := by decide +kernel
theorem scan361279 : batch 361279 = true := by decide +kernel
theorem scan391309 : batch 391309 = true := by decide +kernel
theorem scan421339 : batch 421339 = true := by decide +kernel
theorem scan481399 : batch 481399 = true := by decide +kernel
theorem scan5539 : batch 5539 = true := by decide +kernel
theorem scan35569 : batch 35569 = true := by decide +kernel
theorem scan125659 : batch 125659 = true := by decide +kernel
theorem scan155689 : batch 155689 = true := by decide +kernel
theorem scan185719 : batch 185719 = true := by decide +kernel
theorem scan245779 : batch 245779 = true := by decide +kernel
theorem scan335869 : batch 335869 = true := by decide +kernel
theorem scan425959 : batch 425959 = true := by decide +kernel
theorem scan486019 : batch 486019 = true := by decide +kernel
theorem scan7849 : batch 7849 = true := by decide +kernel
theorem scan37879 : batch 37879 = true := by decide +kernel
theorem scan67909 : batch 67909 = true := by decide +kernel
theorem scan127969 : batch 127969 = true := by decide +kernel
theorem scan218059 : batch 218059 = true := by decide +kernel
theorem scan308149 : batch 308149 = true := by decide +kernel
theorem scan368209 : batch 368209 = true := by decide +kernel
theorem scan398239 : batch 398239 = true := by decide +kernel
theorem scan428269 : batch 428269 = true := by decide +kernel
theorem scan49429 : batch 49429 = true := by decide +kernel
theorem scan139519 : batch 139519 = true := by decide +kernel
theorem scan229609 : batch 229609 = true := by decide +kernel
theorem scan289669 : batch 289669 = true := by decide +kernel
theorem scan319699 : batch 319699 = true := by decide +kernel
theorem scan349729 : batch 349729 = true := by decide +kernel
theorem scan439819 : batch 439819 = true := by decide +kernel
theorem scan469849 : batch 469849 = true := by decide +kernel
theorem scan499879 : batch 499879 = true := by decide +kernel
theorem scan21709 : batch 21709 = true := by decide +kernel
theorem scan111799 : batch 111799 = true := by decide +kernel
theorem scan171859 : batch 171859 = true := by decide +kernel
theorem scan201889 : batch 201889 = true := by decide +kernel
theorem scan231919 : batch 231919 = true := by decide +kernel
theorem scan322009 : batch 322009 = true := by decide +kernel
theorem scan352039 : batch 352039 = true := by decide +kernel
theorem scan382069 : batch 382069 = true := by decide +kernel
theorem scan442129 : batch 442129 = true := by decide +kernel
theorem scan86389 : batch 86389 = true := by decide +kernel
theorem scan116419 : batch 116419 = true := by decide +kernel
theorem scan146449 : batch 146449 = true := by decide +kernel
theorem scan206509 : batch 206509 = true := by decide +kernel
theorem scan296599 : batch 296599 = true := by decide +kernel
theorem scan386689 : batch 386689 = true := by decide +kernel
theorem scan446749 : batch 446749 = true := by decide +kernel
theorem scan476779 : batch 476779 = true := by decide +kernel
theorem scan506809 : batch 506809 = true := by decide +kernel
theorem scan28639 : batch 28639 = true := by decide +kernel
theorem scan88699 : batch 88699 = true := by decide +kernel
theorem scan178789 : batch 178789 = true := by decide +kernel
theorem scan268879 : batch 268879 = true := by decide +kernel
theorem scan328939 : batch 328939 = true := by decide +kernel
theorem scan358969 : batch 358969 = true := by decide +kernel
theorem scan388999 : batch 388999 = true := by decide +kernel
theorem scan479089 : batch 479089 = true := by decide +kernel
theorem scan509119 : batch 509119 = true := by decide +kernel
theorem scan5749 : batch 5749 = true := by decide +kernel
theorem scan35779 : batch 35779 = true := by decide +kernel
theorem scan95839 : batch 95839 = true := by decide +kernel
theorem scan185929 : batch 185929 = true := by decide +kernel
theorem scan276019 : batch 276019 = true := by decide +kernel
theorem scan336079 : batch 336079 = true := by decide +kernel
theorem scan366109 : batch 366109 = true := by decide +kernel
theorem scan396139 : batch 396139 = true := by decide +kernel
theorem scan486229 : batch 486229 = true := by decide +kernel
theorem scan68119 : batch 68119 = true := by decide +kernel
theorem scan158209 : batch 158209 = true := by decide +kernel
theorem scan218269 : batch 218269 = true := by decide +kernel
theorem scan248299 : batch 248299 = true := by decide +kernel
theorem scan278329 : batch 278329 = true := by decide +kernel
theorem scan368419 : batch 368419 = true := by decide +kernel
theorem scan398449 : batch 398449 = true := by decide +kernel
theorem scan428479 : batch 428479 = true := by decide +kernel
theorem scan488539 : batch 488539 = true := by decide +kernel
theorem scan12679 : batch 12679 = true := by decide +kernel
theorem scan42709 : batch 42709 = true := by decide +kernel
theorem scan132799 : batch 132799 = true := by decide +kernel
theorem scan162829 : batch 162829 = true := by decide +kernel
theorem scan192859 : batch 192859 = true := by decide +kernel
theorem scan252919 : batch 252919 = true := by decide +kernel
theorem scan343009 : batch 343009 = true := by decide +kernel
theorem scan433099 : batch 433099 = true := by decide +kernel
theorem scan493159 : batch 493159 = true := by decide +kernel
theorem scan14989 : batch 14989 = true := by decide +kernel
theorem scan45019 : batch 45019 = true := by decide +kernel
theorem scan75049 : batch 75049 = true := by decide +kernel
theorem scan135109 : batch 135109 = true := by decide +kernel
theorem scan225199 : batch 225199 = true := by decide +kernel
theorem scan315289 : batch 315289 = true := by decide +kernel
theorem scan375349 : batch 375349 = true := by decide +kernel
theorem scan405379 : batch 405379 = true := by decide +kernel
theorem scan435409 : batch 435409 = true := by decide +kernel
theorem scan17299 : batch 17299 = true := by decide +kernel
theorem scan107389 : batch 107389 = true := by decide +kernel
theorem scan197479 : batch 197479 = true := by decide +kernel
theorem scan257539 : batch 257539 = true := by decide +kernel
theorem scan287569 : batch 287569 = true := by decide +kernel
theorem scan317599 : batch 317599 = true := by decide +kernel
theorem scan407689 : batch 407689 = true := by decide +kernel
theorem scan437719 : batch 437719 = true := by decide +kernel
theorem scan467749 : batch 467749 = true := by decide +kernel
theorem scan21919 : batch 21919 = true := by decide +kernel
theorem scan51949 : batch 51949 = true := by decide +kernel
theorem scan81979 : batch 81979 = true := by decide +kernel
theorem scan172069 : batch 172069 = true := by decide +kernel
theorem scan202099 : batch 202099 = true := by decide +kernel
theorem scan232129 : batch 232129 = true := by decide +kernel
theorem scan292189 : batch 292189 = true := by decide +kernel
theorem scan382279 : batch 382279 = true := by decide +kernel
theorem scan472369 : batch 472369 = true := by decide +kernel
theorem scan54259 : batch 54259 = true := by decide +kernel
theorem scan84289 : batch 84289 = true := by decide +kernel
theorem scan114319 : batch 114319 = true := by decide +kernel
theorem scan174379 : batch 174379 = true := by decide +kernel
theorem scan264469 : batch 264469 = true := by decide +kernel
theorem scan354559 : batch 354559 = true := by decide +kernel
theorem scan414619 : batch 414619 = true := by decide +kernel
theorem scan444649 : batch 444649 = true := by decide +kernel
theorem scan474679 : batch 474679 = true := by decide +kernel
theorem scan61399 : batch 61399 = true := by decide +kernel
theorem scan91429 : batch 91429 = true := by decide +kernel
theorem scan121459 : batch 121459 = true := by decide +kernel
theorem scan181519 : batch 181519 = true := by decide +kernel
theorem scan271609 : batch 271609 = true := by decide +kernel
theorem scan361699 : batch 361699 = true := by decide +kernel
theorem scan421759 : batch 421759 = true := by decide +kernel
theorem scan451789 : batch 451789 = true := by decide +kernel
theorem scan481819 : batch 481819 = true := by decide +kernel
theorem scan3649 : batch 3649 = true := by decide +kernel
theorem scan63709 : batch 63709 = true := by decide +kernel
theorem scan153799 : batch 153799 = true := by decide +kernel
theorem scan243889 : batch 243889 = true := by decide +kernel
theorem scan303949 : batch 303949 = true := by decide +kernel
theorem scan333979 : batch 333979 = true := by decide +kernel
theorem scan364009 : batch 364009 = true := by decide +kernel
theorem scan454099 : batch 454099 = true := by decide +kernel
theorem scan484129 : batch 484129 = true := by decide +kernel
theorem scan8269 : batch 8269 = true := by decide +kernel
theorem scan68329 : batch 68329 = true := by decide +kernel
theorem scan98359 : batch 98359 = true := by decide +kernel
theorem scan128389 : batch 128389 = true := by decide +kernel
theorem scan218479 : batch 218479 = true := by decide +kernel
theorem scan248509 : batch 248509 = true := by decide +kernel
theorem scan278539 : batch 278539 = true := by decide +kernel
theorem scan338599 : batch 338599 = true := by decide +kernel
theorem scan428689 : batch 428689 = true := by decide +kernel
theorem scan10579 : batch 10579 = true := by decide +kernel
theorem scan100669 : batch 100669 = true := by decide +kernel
theorem scan130699 : batch 130699 = true := by decide +kernel
theorem scan160729 : batch 160729 = true := by decide +kernel
theorem scan220789 : batch 220789 = true := by decide +kernel
theorem scan310879 : batch 310879 = true := by decide +kernel
theorem scan400969 : batch 400969 = true := by decide +kernel
theorem scan461029 : batch 461029 = true := by decide +kernel
theorem scan491059 : batch 491059 = true := by decide +kernel
theorem scan22129 : batch 22129 = true := by decide +kernel
theorem scan52159 : batch 52159 = true := by decide +kernel
theorem scan82189 : batch 82189 = true := by decide +kernel
theorem scan142249 : batch 142249 = true := by decide +kernel
theorem scan232339 : batch 232339 = true := by decide +kernel
theorem scan322429 : batch 322429 = true := by decide +kernel
theorem scan382489 : batch 382489 = true := by decide +kernel
theorem scan412519 : batch 412519 = true := by decide +kernel
theorem scan442549 : batch 442549 = true := by decide +kernel
theorem scan24439 : batch 24439 = true := by decide +kernel
theorem scan114529 : batch 114529 = true := by decide +kernel
theorem scan204619 : batch 204619 = true := by decide +kernel
theorem scan264679 : batch 264679 = true := by decide +kernel
theorem scan294709 : batch 294709 = true := by decide +kernel
theorem scan324739 : batch 324739 = true := by decide +kernel
theorem scan414829 : batch 414829 = true := by decide +kernel
theorem scan444859 : batch 444859 = true := by decide +kernel
theorem scan474889 : batch 474889 = true := by decide +kernel
theorem scan29059 : batch 29059 = true := by decide +kernel
theorem scan59089 : batch 59089 = true := by decide +kernel
theorem scan89119 : batch 89119 = true := by decide +kernel
theorem scan179209 : batch 179209 = true := by decide +kernel
theorem scan209239 : batch 209239 = true := by decide +kernel
theorem scan239269 : batch 239269 = true := by decide +kernel
theorem scan299329 : batch 299329 = true := by decide +kernel
theorem scan389419 : batch 389419 = true := by decide +kernel
theorem scan479509 : batch 479509 = true := by decide +kernel
theorem scan61819 : batch 61819 = true := by decide +kernel
theorem scan121879 : batch 121879 = true := by decide +kernel
theorem scan151909 : batch 151909 = true := by decide +kernel
theorem scan181939 : batch 181939 = true := by decide +kernel
theorem scan272029 : batch 272029 = true := by decide +kernel
theorem scan302059 : batch 302059 = true := by decide +kernel
theorem scan332089 : batch 332089 = true := by decide +kernel
theorem scan392149 : batch 392149 = true := by decide +kernel
theorem scan482239 : batch 482239 = true := by decide +kernel
theorem scan4069 : batch 4069 = true := by decide +kernel
theorem scan34099 : batch 34099 = true := by decide +kernel
theorem scan64129 : batch 64129 = true := by decide +kernel
theorem scan154219 : batch 154219 = true := by decide +kernel
theorem scan184249 : batch 184249 = true := by decide +kernel
theorem scan214279 : batch 214279 = true := by decide +kernel
theorem scan274339 : batch 274339 = true := by decide +kernel
theorem scan364429 : batch 364429 = true := by decide +kernel
theorem scan454519 : batch 454519 = true := by decide +kernel
theorem scan36409 : batch 36409 = true := by decide +kernel
theorem scan66439 : batch 66439 = true := by decide +kernel
theorem scan96469 : batch 96469 = true := by decide +kernel
theorem scan156529 : batch 156529 = true := by decide +kernel
theorem scan246619 : batch 246619 = true := by decide +kernel
theorem scan336709 : batch 336709 = true := by decide +kernel
theorem scan396769 : batch 396769 = true := by decide +kernel
theorem scan426799 : batch 426799 = true := by decide +kernel
theorem scan456829 : batch 456829 = true := by decide +kernel
theorem scan10999 : batch 10999 = true := by decide +kernel
theorem scan101089 : batch 101089 = true := by decide +kernel
theorem scan161149 : batch 161149 = true := by decide +kernel
theorem scan191179 : batch 191179 = true := by decide +kernel
theorem scan221209 : batch 221209 = true := by decide +kernel
theorem scan311299 : batch 311299 = true := by decide +kernel
theorem scan341329 : batch 341329 = true := by decide +kernel
theorem scan371359 : batch 371359 = true := by decide +kernel
theorem scan431419 : batch 431419 = true := by decide +kernel
theorem scan43339 : batch 43339 = true := by decide +kernel
theorem scan73369 : batch 73369 = true := by decide +kernel
theorem scan103399 : batch 103399 = true := by decide +kernel
theorem scan193489 : batch 193489 = true := by decide +kernel
theorem scan223519 : batch 223519 = true := by decide +kernel
theorem scan253549 : batch 253549 = true := by decide +kernel
theorem scan313609 : batch 313609 = true := by decide +kernel
theorem scan403699 : batch 403699 = true := by decide +kernel
theorem scan493789 : batch 493789 = true := by decide +kernel
theorem scan24859 : batch 24859 = true := by decide +kernel
theorem scan114949 : batch 114949 = true := by decide +kernel
theorem scan144979 : batch 144979 = true := by decide +kernel
theorem scan175009 : batch 175009 = true := by decide +kernel
theorem scan235069 : batch 235069 = true := by decide +kernel
theorem scan325159 : batch 325159 = true := by decide +kernel
theorem scan415249 : batch 415249 = true := by decide +kernel
theorem scan475309 : batch 475309 = true := by decide +kernel
theorem scan505339 : batch 505339 = true := by decide +kernel
theorem scan27169 : batch 27169 = true := by decide +kernel
theorem scan57199 : batch 57199 = true := by decide +kernel
theorem scan117259 : batch 117259 = true := by decide +kernel
theorem scan207349 : batch 207349 = true := by decide +kernel
theorem scan297439 : batch 297439 = true := by decide +kernel
theorem scan357499 : batch 357499 = true := by decide +kernel
theorem scan387529 : batch 387529 = true := by decide +kernel
theorem scan417559 : batch 417559 = true := by decide +kernel
theorem scan507649 : batch 507649 = true := by decide +kernel
theorem scan11209 : batch 11209 = true := by decide +kernel
theorem scan41239 : batch 41239 = true := by decide +kernel
theorem scan71269 : batch 71269 = true := by decide +kernel
theorem scan161359 : batch 161359 = true := by decide +kernel
theorem scan191389 : batch 191389 = true := by decide +kernel
theorem scan221419 : batch 221419 = true := by decide +kernel
theorem scan281479 : batch 281479 = true := by decide +kernel
theorem scan371569 : batch 371569 = true := by decide +kernel
theorem scan461659 : batch 461659 = true := by decide +kernel
theorem scan43549 : batch 43549 = true := by decide +kernel
theorem scan73579 : batch 73579 = true := by decide +kernel
theorem scan103609 : batch 103609 = true := by decide +kernel
theorem scan163669 : batch 163669 = true := by decide +kernel
theorem scan253759 : batch 253759 = true := by decide +kernel
theorem scan343849 : batch 343849 = true := by decide +kernel
theorem scan403909 : batch 403909 = true := by decide +kernel
theorem scan433939 : batch 433939 = true := by decide +kernel
theorem scan463969 : batch 463969 = true := by decide +kernel
theorem scan18139 : batch 18139 = true := by decide +kernel
theorem scan108229 : batch 108229 = true := by decide +kernel
theorem scan168289 : batch 168289 = true := by decide +kernel
theorem scan198319 : batch 198319 = true := by decide +kernel
theorem scan228349 : batch 228349 = true := by decide +kernel
theorem scan318439 : batch 318439 = true := by decide +kernel
theorem scan348469 : batch 348469 = true := by decide +kernel
theorem scan378499 : batch 378499 = true := by decide +kernel
theorem scan438559 : batch 438559 = true := by decide +kernel
theorem scan50479 : batch 50479 = true := by decide +kernel
theorem scan80509 : batch 80509 = true := by decide +kernel
theorem scan110539 : batch 110539 = true := by decide +kernel
theorem scan200629 : batch 200629 = true := by decide +kernel
theorem scan230659 : batch 230659 = true := by decide +kernel
theorem scan260689 : batch 260689 = true := by decide +kernel
theorem scan320749 : batch 320749 = true := by decide +kernel
theorem scan410839 : batch 410839 = true := by decide +kernel
theorem scan500929 : batch 500929 = true := by decide +kernel
theorem scan82819 : batch 82819 = true := by decide +kernel
theorem scan112849 : batch 112849 = true := by decide +kernel
theorem scan142879 : batch 142879 = true := by decide +kernel
theorem scan202939 : batch 202939 = true := by decide +kernel
theorem scan293029 : batch 293029 = true := by decide +kernel
theorem scan383119 : batch 383119 = true := by decide +kernel
theorem scan443179 : batch 443179 = true := by decide +kernel
theorem scan473209 : batch 473209 = true := by decide +kernel
theorem scan503239 : batch 503239 = true := by decide +kernel
theorem scan57409 : batch 57409 = true := by decide +kernel
theorem scan147499 : batch 147499 = true := by decide +kernel
theorem scan207559 : batch 207559 = true := by decide +kernel
theorem scan237589 : batch 237589 = true := by decide +kernel
theorem scan267619 : batch 267619 = true := by decide +kernel
theorem scan357709 : batch 357709 = true := by decide +kernel
theorem scan387739 : batch 387739 = true := by decide +kernel
theorem scan417769 : batch 417769 = true := by decide +kernel
theorem scan477829 : batch 477829 = true := by decide +kernel
theorem scan29689 : batch 29689 = true := by decide +kernel
theorem scan89749 : batch 89749 = true := by decide +kernel
theorem scan119779 : batch 119779 = true := by decide +kernel
theorem scan149809 : batch 149809 = true := by decide +kernel
theorem scan239899 : batch 239899 = true := by decide +kernel
theorem scan269929 : batch 269929 = true := by decide +kernel
theorem scan299959 : batch 299959 = true := by decide +kernel
theorem scan360019 : batch 360019 = true := by decide +kernel
theorem scan450109 : batch 450109 = true := by decide +kernel

theorem checked : complete 79 = true := by
  unfold complete
  rw [expand]
  exact cons scan79 (cons scan60139 (cons scan150229 (cons scan240319 (
    cons scan300379 (cons scan330409 (cons scan360439 (cons scan450529 (
    cons scan480559 (cons scan32419 (cons scan122509 (cons scan182569 (
    cons scan212599 (cons scan242629 (cons scan332719 (cons scan362749 (
    cons scan392779 (cons scan452839 (cons scan43969 (cons scan104029 (
    cons scan134059 (cons scan164089 (cons scan254179 (cons scan284209 (
    cons scan314239 (cons scan374299 (cons scan464389 (cons scan16249 (
    cons scan46279 (cons scan136369 (cons scan166399 (cons scan196429 (
    cons scan256489 (cons scan346579 (cons scan436669 (cons scan496729 (
    cons scan20869 (cons scan110959 (cons scan201049 (cons scan261109 (
    cons scan291139 (cons scan321169 (cons scan411259 (cons scan441289 (
    cons scan471319 (cons scan83239 (cons scan143299 (cons scan173329 (
    cons scan203359 (cons scan293449 (cons scan323479 (cons scan353509 (
    cons scan413569 (cons scan503659 (cons scan25489 (cons scan55519 (
    cons scan85549 (cons scan175639 (cons scan205669 (cons scan235699 (
    cons scan295759 (cons scan385849 (cons scan475939 (cons scan60979 (
    cons scan151069 (cons scan211129 (cons scan241159 (cons scan271189 (
    cons scan361279 (cons scan391309 (cons scan421339 (cons scan481399 (
    cons scan5539 (cons scan35569 (cons scan125659 (cons scan155689 (
    cons scan185719 (cons scan245779 (cons scan335869 (cons scan425959 (
    cons scan486019 (cons scan7849 (cons scan37879 (cons scan67909 (
    cons scan127969 (cons scan218059 (cons scan308149 (cons scan368209 (
    cons scan398239 (cons scan428269 (cons scan49429 (cons scan139519 (
    cons scan229609 (cons scan289669 (cons scan319699 (cons scan349729 (
    cons scan439819 (cons scan469849 (cons scan499879 (cons scan21709 (
    cons scan111799 (cons scan171859 (cons scan201889 (cons scan231919 (
    cons scan322009 (cons scan352039 (cons scan382069 (cons scan442129 (
    cons scan86389 (cons scan116419 (cons scan146449 (cons scan206509 (
    cons scan296599 (cons scan386689 (cons scan446749 (cons scan476779 (
    cons scan506809 (cons scan28639 (cons scan88699 (cons scan178789 (
    cons scan268879 (cons scan328939 (cons scan358969 (cons scan388999 (
    cons scan479089 (cons scan509119 (cons scan5749 (cons scan35779 (
    cons scan95839 (cons scan185929 (cons scan276019 (cons scan336079 (
    cons scan366109 (cons scan396139 (cons scan486229 (cons scan68119 (
    cons scan158209 (cons scan218269 (cons scan248299 (cons scan278329 (
    cons scan368419 (cons scan398449 (cons scan428479 (cons scan488539 (
    cons scan12679 (cons scan42709 (cons scan132799 (cons scan162829 (
    cons scan192859 (cons scan252919 (cons scan343009 (cons scan433099 (
    cons scan493159 (cons scan14989 (cons scan45019 (cons scan75049 (
    cons scan135109 (cons scan225199 (cons scan315289 (cons scan375349 (
    cons scan405379 (cons scan435409 (cons scan17299 (cons scan107389 (
    cons scan197479 (cons scan257539 (cons scan287569 (cons scan317599 (
    cons scan407689 (cons scan437719 (cons scan467749 (cons scan21919 (
    cons scan51949 (cons scan81979 (cons scan172069 (cons scan202099 (
    cons scan232129 (cons scan292189 (cons scan382279 (cons scan472369 (
    cons scan54259 (cons scan84289 (cons scan114319 (cons scan174379 (
    cons scan264469 (cons scan354559 (cons scan414619 (cons scan444649 (
    cons scan474679 (cons scan61399 (cons scan91429 (cons scan121459 (
    cons scan181519 (cons scan271609 (cons scan361699 (cons scan421759 (
    cons scan451789 (cons scan481819 (cons scan3649 (cons scan63709 (
    cons scan153799 (cons scan243889 (cons scan303949 (cons scan333979 (
    cons scan364009 (cons scan454099 (cons scan484129 (cons scan8269 (
    cons scan68329 (cons scan98359 (cons scan128389 (cons scan218479 (
    cons scan248509 (cons scan278539 (cons scan338599 (cons scan428689 (
    cons scan10579 (cons scan100669 (cons scan130699 (cons scan160729 (
    cons scan220789 (cons scan310879 (cons scan400969 (cons scan461029 (
    cons scan491059 (cons scan22129 (cons scan52159 (cons scan82189 (
    cons scan142249 (cons scan232339 (cons scan322429 (cons scan382489 (
    cons scan412519 (cons scan442549 (cons scan24439 (cons scan114529 (
    cons scan204619 (cons scan264679 (cons scan294709 (cons scan324739 (
    cons scan414829 (cons scan444859 (cons scan474889 (cons scan29059 (
    cons scan59089 (cons scan89119 (cons scan179209 (cons scan209239 (
    cons scan239269 (cons scan299329 (cons scan389419 (cons scan479509 (
    cons scan61819 (cons scan121879 (cons scan151909 (cons scan181939 (
    cons scan272029 (cons scan302059 (cons scan332089 (cons scan392149 (
    cons scan482239 (cons scan4069 (cons scan34099 (cons scan64129 (
    cons scan154219 (cons scan184249 (cons scan214279 (cons scan274339 (
    cons scan364429 (cons scan454519 (cons scan36409 (cons scan66439 (
    cons scan96469 (cons scan156529 (cons scan246619 (cons scan336709 (
    cons scan396769 (cons scan426799 (cons scan456829 (cons scan10999 (
    cons scan101089 (cons scan161149 (cons scan191179 (cons scan221209 (
    cons scan311299 (cons scan341329 (cons scan371359 (cons scan431419 (
    cons scan43339 (cons scan73369 (cons scan103399 (cons scan193489 (
    cons scan223519 (cons scan253549 (cons scan313609 (cons scan403699 (
    cons scan493789 (cons scan24859 (cons scan114949 (cons scan144979 (
    cons scan175009 (cons scan235069 (cons scan325159 (cons scan415249 (
    cons scan475309 (cons scan505339 (cons scan27169 (cons scan57199 (
    cons scan117259 (cons scan207349 (cons scan297439 (cons scan357499 (
    cons scan387529 (cons scan417559 (cons scan507649 (cons scan11209 (
    cons scan41239 (cons scan71269 (cons scan161359 (cons scan191389 (
    cons scan221419 (cons scan281479 (cons scan371569 (cons scan461659 (
    cons scan43549 (cons scan73579 (cons scan103609 (cons scan163669 (
    cons scan253759 (cons scan343849 (cons scan403909 (cons scan433939 (
    cons scan463969 (cons scan18139 (cons scan108229 (cons scan168289 (
    cons scan198319 (cons scan228349 (cons scan318439 (cons scan348469 (
    cons scan378499 (cons scan438559 (cons scan50479 (cons scan80509 (
    cons scan110539 (cons scan200629 (cons scan230659 (cons scan260689 (
    cons scan320749 (cons scan410839 (cons scan500929 (cons scan82819 (
    cons scan112849 (cons scan142879 (cons scan202939 (cons scan293029 (
    cons scan383119 (cons scan443179 (cons scan473209 (cons scan503239 (
    cons scan57409 (cons scan147499 (cons scan207559 (cons scan237589 (
    cons scan267619 (cons scan357709 (cons scan387739 (cons scan417769 (
    cons scan477829 (cons scan29689 (cons scan89749 (cons scan119779 (
    cons scan149809 (cons scan239899 (cons scan269929 (cons scan299959 (
    cons scan360019 (cons scan450109 (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Oct.Shift.Sweep.B79
