import Bands

/-! Finite sieve for eligible integers congruent to 109 modulo 210. -/

namespace Oct.Shift.Sweep.B109

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem expand : run front 210 109 =
    [2419,92509,122539,152569,212629,302719,392809,452869,482899,4729,34759,94819,184909,274999,335059,365089,395119,485209,16279,106369,196459,256519,286549,316579,406669,436699,466729,78649,138709,168739,198769,288859,318889,348919,408979,499069,53239,83269,113299,173359,263449,353539,413599,443629,473659,55549,145639,235729,295789,325819,355849,445939,475969,505999,27829,117919,177979,208009,238039,328129,358159,388189,448249,2629,62689,152779,242869,302929,332959,362989,453079,483109,34969,125059,185119,215149,245179,335269,365299,395329,455389,9559,99649,129679,159709,219769,309859,399949,460009,490039,11869,41899,101959,192049,282139,342199,372229,402259,492349,74239,164329,224389,254419,284449,374539,404569,434599,494659,18799,48829,138919,168949,198979,259039,349129,439219,499279,21109,51139,81169,141229,231319,321409,381469,411499,441529,35389,65419,95449,155509,245599,335689,395749,425779,455809,37699,127789,217879,277939,307969,337999,428089,458119,488149,42319,72349,102379,192469,222499,252529,312589,402679,492769,74659,104689,134719,194779,284869,374959,435019,465049,495079,16909,76969,167059,257149,317209,347239,377269,467359,497389,21529,81589,111619,141649,231739,261769,291799,351859,441949,23839,113929,143959,173989,234049,324139,414229,474289,504319,10819,70879,100909,130939,221029,251059,281089,341149,431239,13129,103219,133249,163279,223339,313429,403519,463579,493609,77809,167899,227959,257989,288019,378109,408139,438169,498229,50089,110149,140179,170209,260299,290329,320359,380419,470509,22369,52399,142489,172519,202549,262609,352699,442789,502849,26989,117079,207169,267229,297259,327289,417379,447409,477439,89359,149419,179449,209479,299569,329599,359629,419689,509779,34129,124219,214309,274369,304399,334429,424519,454549,484579,6409,96499,156559,186589,216619,306709,336739,366769,426829,38749,68779,98809,188899,218929,248959,309019,399109,489199,13339,73399,163489,253579,313639,343669,373699,463789,493819,45679,135769,195829,225859,255889,345979,376009,406039,466099,57229,117289,147319,177349,267439,297469,327499,387559,477649,29509,59539,149629,179659,209689,269749,359839,449929,509989,1999,92089,182179,242239,272269,302299,392389,422419,452449,13549,103639,163699,193729,223759,313849,343879,373909,433969,45889,75919,105949,196039,226069,256099,316159,406249,496339,20479,80539,170629,260719,320779,350809,380839,470929,500959,52819,142909,202969,232999,263029,353119,383149,413179,473239,25099,85159,115189,145219,235309,265339,295369,355429,445519,29719,59749,119809,209899,299989,360049,390079,420109,510199] := by decide +kernel

theorem scan2419 : batch 2419 = true := by decide +kernel
theorem scan92509 : batch 92509 = true := by decide +kernel
theorem scan122539 : batch 122539 = true := by decide +kernel
theorem scan152569 : batch 152569 = true := by decide +kernel
theorem scan212629 : batch 212629 = true := by decide +kernel
theorem scan302719 : batch 302719 = true := by decide +kernel
theorem scan392809 : batch 392809 = true := by decide +kernel
theorem scan452869 : batch 452869 = true := by decide +kernel
theorem scan482899 : batch 482899 = true := by decide +kernel
theorem scan4729 : batch 4729 = true := by decide +kernel
theorem scan34759 : batch 34759 = true := by decide +kernel
theorem scan94819 : batch 94819 = true := by decide +kernel
theorem scan184909 : batch 184909 = true := by decide +kernel
theorem scan274999 : batch 274999 = true := by decide +kernel
theorem scan335059 : batch 335059 = true := by decide +kernel
theorem scan365089 : batch 365089 = true := by decide +kernel
theorem scan395119 : batch 395119 = true := by decide +kernel
theorem scan485209 : batch 485209 = true := by decide +kernel
theorem scan16279 : batch 16279 = true := by decide +kernel
theorem scan106369 : batch 106369 = true := by decide +kernel
theorem scan196459 : batch 196459 = true := by decide +kernel
theorem scan256519 : batch 256519 = true := by decide +kernel
theorem scan286549 : batch 286549 = true := by decide +kernel
theorem scan316579 : batch 316579 = true := by decide +kernel
theorem scan406669 : batch 406669 = true := by decide +kernel
theorem scan436699 : batch 436699 = true := by decide +kernel
theorem scan466729 : batch 466729 = true := by decide +kernel
theorem scan78649 : batch 78649 = true := by decide +kernel
theorem scan138709 : batch 138709 = true := by decide +kernel
theorem scan168739 : batch 168739 = true := by decide +kernel
theorem scan198769 : batch 198769 = true := by decide +kernel
theorem scan288859 : batch 288859 = true := by decide +kernel
theorem scan318889 : batch 318889 = true := by decide +kernel
theorem scan348919 : batch 348919 = true := by decide +kernel
theorem scan408979 : batch 408979 = true := by decide +kernel
theorem scan499069 : batch 499069 = true := by decide +kernel
theorem scan53239 : batch 53239 = true := by decide +kernel
theorem scan83269 : batch 83269 = true := by decide +kernel
theorem scan113299 : batch 113299 = true := by decide +kernel
theorem scan173359 : batch 173359 = true := by decide +kernel
theorem scan263449 : batch 263449 = true := by decide +kernel
theorem scan353539 : batch 353539 = true := by decide +kernel
theorem scan413599 : batch 413599 = true := by decide +kernel
theorem scan443629 : batch 443629 = true := by decide +kernel
theorem scan473659 : batch 473659 = true := by decide +kernel
theorem scan55549 : batch 55549 = true := by decide +kernel
theorem scan145639 : batch 145639 = true := by decide +kernel
theorem scan235729 : batch 235729 = true := by decide +kernel
theorem scan295789 : batch 295789 = true := by decide +kernel
theorem scan325819 : batch 325819 = true := by decide +kernel
theorem scan355849 : batch 355849 = true := by decide +kernel
theorem scan445939 : batch 445939 = true := by decide +kernel
theorem scan475969 : batch 475969 = true := by decide +kernel
theorem scan505999 : batch 505999 = true := by decide +kernel
theorem scan27829 : batch 27829 = true := by decide +kernel
theorem scan117919 : batch 117919 = true := by decide +kernel
theorem scan177979 : batch 177979 = true := by decide +kernel
theorem scan208009 : batch 208009 = true := by decide +kernel
theorem scan238039 : batch 238039 = true := by decide +kernel
theorem scan328129 : batch 328129 = true := by decide +kernel
theorem scan358159 : batch 358159 = true := by decide +kernel
theorem scan388189 : batch 388189 = true := by decide +kernel
theorem scan448249 : batch 448249 = true := by decide +kernel
theorem scan2629 : batch 2629 = true := by decide +kernel
theorem scan62689 : batch 62689 = true := by decide +kernel
theorem scan152779 : batch 152779 = true := by decide +kernel
theorem scan242869 : batch 242869 = true := by decide +kernel
theorem scan302929 : batch 302929 = true := by decide +kernel
theorem scan332959 : batch 332959 = true := by decide +kernel
theorem scan362989 : batch 362989 = true := by decide +kernel
theorem scan453079 : batch 453079 = true := by decide +kernel
theorem scan483109 : batch 483109 = true := by decide +kernel
theorem scan34969 : batch 34969 = true := by decide +kernel
theorem scan125059 : batch 125059 = true := by decide +kernel
theorem scan185119 : batch 185119 = true := by decide +kernel
theorem scan215149 : batch 215149 = true := by decide +kernel
theorem scan245179 : batch 245179 = true := by decide +kernel
theorem scan335269 : batch 335269 = true := by decide +kernel
theorem scan365299 : batch 365299 = true := by decide +kernel
theorem scan395329 : batch 395329 = true := by decide +kernel
theorem scan455389 : batch 455389 = true := by decide +kernel
theorem scan9559 : batch 9559 = true := by decide +kernel
theorem scan99649 : batch 99649 = true := by decide +kernel
theorem scan129679 : batch 129679 = true := by decide +kernel
theorem scan159709 : batch 159709 = true := by decide +kernel
theorem scan219769 : batch 219769 = true := by decide +kernel
theorem scan309859 : batch 309859 = true := by decide +kernel
theorem scan399949 : batch 399949 = true := by decide +kernel
theorem scan460009 : batch 460009 = true := by decide +kernel
theorem scan490039 : batch 490039 = true := by decide +kernel
theorem scan11869 : batch 11869 = true := by decide +kernel
theorem scan41899 : batch 41899 = true := by decide +kernel
theorem scan101959 : batch 101959 = true := by decide +kernel
theorem scan192049 : batch 192049 = true := by decide +kernel
theorem scan282139 : batch 282139 = true := by decide +kernel
theorem scan342199 : batch 342199 = true := by decide +kernel
theorem scan372229 : batch 372229 = true := by decide +kernel
theorem scan402259 : batch 402259 = true := by decide +kernel
theorem scan492349 : batch 492349 = true := by decide +kernel
theorem scan74239 : batch 74239 = true := by decide +kernel
theorem scan164329 : batch 164329 = true := by decide +kernel
theorem scan224389 : batch 224389 = true := by decide +kernel
theorem scan254419 : batch 254419 = true := by decide +kernel
theorem scan284449 : batch 284449 = true := by decide +kernel
theorem scan374539 : batch 374539 = true := by decide +kernel
theorem scan404569 : batch 404569 = true := by decide +kernel
theorem scan434599 : batch 434599 = true := by decide +kernel
theorem scan494659 : batch 494659 = true := by decide +kernel
theorem scan18799 : batch 18799 = true := by decide +kernel
theorem scan48829 : batch 48829 = true := by decide +kernel
theorem scan138919 : batch 138919 = true := by decide +kernel
theorem scan168949 : batch 168949 = true := by decide +kernel
theorem scan198979 : batch 198979 = true := by decide +kernel
theorem scan259039 : batch 259039 = true := by decide +kernel
theorem scan349129 : batch 349129 = true := by decide +kernel
theorem scan439219 : batch 439219 = true := by decide +kernel
theorem scan499279 : batch 499279 = true := by decide +kernel
theorem scan21109 : batch 21109 = true := by decide +kernel
theorem scan51139 : batch 51139 = true := by decide +kernel
theorem scan81169 : batch 81169 = true := by decide +kernel
theorem scan141229 : batch 141229 = true := by decide +kernel
theorem scan231319 : batch 231319 = true := by decide +kernel
theorem scan321409 : batch 321409 = true := by decide +kernel
theorem scan381469 : batch 381469 = true := by decide +kernel
theorem scan411499 : batch 411499 = true := by decide +kernel
theorem scan441529 : batch 441529 = true := by decide +kernel
theorem scan35389 : batch 35389 = true := by decide +kernel
theorem scan65419 : batch 65419 = true := by decide +kernel
theorem scan95449 : batch 95449 = true := by decide +kernel
theorem scan155509 : batch 155509 = true := by decide +kernel
theorem scan245599 : batch 245599 = true := by decide +kernel
theorem scan335689 : batch 335689 = true := by decide +kernel
theorem scan395749 : batch 395749 = true := by decide +kernel
theorem scan425779 : batch 425779 = true := by decide +kernel
theorem scan455809 : batch 455809 = true := by decide +kernel
theorem scan37699 : batch 37699 = true := by decide +kernel
theorem scan127789 : batch 127789 = true := by decide +kernel
theorem scan217879 : batch 217879 = true := by decide +kernel
theorem scan277939 : batch 277939 = true := by decide +kernel
theorem scan307969 : batch 307969 = true := by decide +kernel
theorem scan337999 : batch 337999 = true := by decide +kernel
theorem scan428089 : batch 428089 = true := by decide +kernel
theorem scan458119 : batch 458119 = true := by decide +kernel
theorem scan488149 : batch 488149 = true := by decide +kernel
theorem scan42319 : batch 42319 = true := by decide +kernel
theorem scan72349 : batch 72349 = true := by decide +kernel
theorem scan102379 : batch 102379 = true := by decide +kernel
theorem scan192469 : batch 192469 = true := by decide +kernel
theorem scan222499 : batch 222499 = true := by decide +kernel
theorem scan252529 : batch 252529 = true := by decide +kernel
theorem scan312589 : batch 312589 = true := by decide +kernel
theorem scan402679 : batch 402679 = true := by decide +kernel
theorem scan492769 : batch 492769 = true := by decide +kernel
theorem scan74659 : batch 74659 = true := by decide +kernel
theorem scan104689 : batch 104689 = true := by decide +kernel
theorem scan134719 : batch 134719 = true := by decide +kernel
theorem scan194779 : batch 194779 = true := by decide +kernel
theorem scan284869 : batch 284869 = true := by decide +kernel
theorem scan374959 : batch 374959 = true := by decide +kernel
theorem scan435019 : batch 435019 = true := by decide +kernel
theorem scan465049 : batch 465049 = true := by decide +kernel
theorem scan495079 : batch 495079 = true := by decide +kernel
theorem scan16909 : batch 16909 = true := by decide +kernel
theorem scan76969 : batch 76969 = true := by decide +kernel
theorem scan167059 : batch 167059 = true := by decide +kernel
theorem scan257149 : batch 257149 = true := by decide +kernel
theorem scan317209 : batch 317209 = true := by decide +kernel
theorem scan347239 : batch 347239 = true := by decide +kernel
theorem scan377269 : batch 377269 = true := by decide +kernel
theorem scan467359 : batch 467359 = true := by decide +kernel
theorem scan497389 : batch 497389 = true := by decide +kernel
theorem scan21529 : batch 21529 = true := by decide +kernel
theorem scan81589 : batch 81589 = true := by decide +kernel
theorem scan111619 : batch 111619 = true := by decide +kernel
theorem scan141649 : batch 141649 = true := by decide +kernel
theorem scan231739 : batch 231739 = true := by decide +kernel
theorem scan261769 : batch 261769 = true := by decide +kernel
theorem scan291799 : batch 291799 = true := by decide +kernel
theorem scan351859 : batch 351859 = true := by decide +kernel
theorem scan441949 : batch 441949 = true := by decide +kernel
theorem scan23839 : batch 23839 = true := by decide +kernel
theorem scan113929 : batch 113929 = true := by decide +kernel
theorem scan143959 : batch 143959 = true := by decide +kernel
theorem scan173989 : batch 173989 = true := by decide +kernel
theorem scan234049 : batch 234049 = true := by decide +kernel
theorem scan324139 : batch 324139 = true := by decide +kernel
theorem scan414229 : batch 414229 = true := by decide +kernel
theorem scan474289 : batch 474289 = true := by decide +kernel
theorem scan504319 : batch 504319 = true := by decide +kernel
theorem scan10819 : batch 10819 = true := by decide +kernel
theorem scan70879 : batch 70879 = true := by decide +kernel
theorem scan100909 : batch 100909 = true := by decide +kernel
theorem scan130939 : batch 130939 = true := by decide +kernel
theorem scan221029 : batch 221029 = true := by decide +kernel
theorem scan251059 : batch 251059 = true := by decide +kernel
theorem scan281089 : batch 281089 = true := by decide +kernel
theorem scan341149 : batch 341149 = true := by decide +kernel
theorem scan431239 : batch 431239 = true := by decide +kernel
theorem scan13129 : batch 13129 = true := by decide +kernel
theorem scan103219 : batch 103219 = true := by decide +kernel
theorem scan133249 : batch 133249 = true := by decide +kernel
theorem scan163279 : batch 163279 = true := by decide +kernel
theorem scan223339 : batch 223339 = true := by decide +kernel
theorem scan313429 : batch 313429 = true := by decide +kernel
theorem scan403519 : batch 403519 = true := by decide +kernel
theorem scan463579 : batch 463579 = true := by decide +kernel
theorem scan493609 : batch 493609 = true := by decide +kernel
theorem scan77809 : batch 77809 = true := by decide +kernel
theorem scan167899 : batch 167899 = true := by decide +kernel
theorem scan227959 : batch 227959 = true := by decide +kernel
theorem scan257989 : batch 257989 = true := by decide +kernel
theorem scan288019 : batch 288019 = true := by decide +kernel
theorem scan378109 : batch 378109 = true := by decide +kernel
theorem scan408139 : batch 408139 = true := by decide +kernel
theorem scan438169 : batch 438169 = true := by decide +kernel
theorem scan498229 : batch 498229 = true := by decide +kernel
theorem scan50089 : batch 50089 = true := by decide +kernel
theorem scan110149 : batch 110149 = true := by decide +kernel
theorem scan140179 : batch 140179 = true := by decide +kernel
theorem scan170209 : batch 170209 = true := by decide +kernel
theorem scan260299 : batch 260299 = true := by decide +kernel
theorem scan290329 : batch 290329 = true := by decide +kernel
theorem scan320359 : batch 320359 = true := by decide +kernel
theorem scan380419 : batch 380419 = true := by decide +kernel
theorem scan470509 : batch 470509 = true := by decide +kernel
theorem scan22369 : batch 22369 = true := by decide +kernel
theorem scan52399 : batch 52399 = true := by decide +kernel
theorem scan142489 : batch 142489 = true := by decide +kernel
theorem scan172519 : batch 172519 = true := by decide +kernel
theorem scan202549 : batch 202549 = true := by decide +kernel
theorem scan262609 : batch 262609 = true := by decide +kernel
theorem scan352699 : batch 352699 = true := by decide +kernel
theorem scan442789 : batch 442789 = true := by decide +kernel
theorem scan502849 : batch 502849 = true := by decide +kernel
theorem scan26989 : batch 26989 = true := by decide +kernel
theorem scan117079 : batch 117079 = true := by decide +kernel
theorem scan207169 : batch 207169 = true := by decide +kernel
theorem scan267229 : batch 267229 = true := by decide +kernel
theorem scan297259 : batch 297259 = true := by decide +kernel
theorem scan327289 : batch 327289 = true := by decide +kernel
theorem scan417379 : batch 417379 = true := by decide +kernel
theorem scan447409 : batch 447409 = true := by decide +kernel
theorem scan477439 : batch 477439 = true := by decide +kernel
theorem scan89359 : batch 89359 = true := by decide +kernel
theorem scan149419 : batch 149419 = true := by decide +kernel
theorem scan179449 : batch 179449 = true := by decide +kernel
theorem scan209479 : batch 209479 = true := by decide +kernel
theorem scan299569 : batch 299569 = true := by decide +kernel
theorem scan329599 : batch 329599 = true := by decide +kernel
theorem scan359629 : batch 359629 = true := by decide +kernel
theorem scan419689 : batch 419689 = true := by decide +kernel
theorem scan509779 : batch 509779 = true := by decide +kernel
theorem scan34129 : batch 34129 = true := by decide +kernel
theorem scan124219 : batch 124219 = true := by decide +kernel
theorem scan214309 : batch 214309 = true := by decide +kernel
theorem scan274369 : batch 274369 = true := by decide +kernel
theorem scan304399 : batch 304399 = true := by decide +kernel
theorem scan334429 : batch 334429 = true := by decide +kernel
theorem scan424519 : batch 424519 = true := by decide +kernel
theorem scan454549 : batch 454549 = true := by decide +kernel
theorem scan484579 : batch 484579 = true := by decide +kernel
theorem scan6409 : batch 6409 = true := by decide +kernel
theorem scan96499 : batch 96499 = true := by decide +kernel
theorem scan156559 : batch 156559 = true := by decide +kernel
theorem scan186589 : batch 186589 = true := by decide +kernel
theorem scan216619 : batch 216619 = true := by decide +kernel
theorem scan306709 : batch 306709 = true := by decide +kernel
theorem scan336739 : batch 336739 = true := by decide +kernel
theorem scan366769 : batch 366769 = true := by decide +kernel
theorem scan426829 : batch 426829 = true := by decide +kernel
theorem scan38749 : batch 38749 = true := by decide +kernel
theorem scan68779 : batch 68779 = true := by decide +kernel
theorem scan98809 : batch 98809 = true := by decide +kernel
theorem scan188899 : batch 188899 = true := by decide +kernel
theorem scan218929 : batch 218929 = true := by decide +kernel
theorem scan248959 : batch 248959 = true := by decide +kernel
theorem scan309019 : batch 309019 = true := by decide +kernel
theorem scan399109 : batch 399109 = true := by decide +kernel
theorem scan489199 : batch 489199 = true := by decide +kernel
theorem scan13339 : batch 13339 = true := by decide +kernel
theorem scan73399 : batch 73399 = true := by decide +kernel
theorem scan163489 : batch 163489 = true := by decide +kernel
theorem scan253579 : batch 253579 = true := by decide +kernel
theorem scan313639 : batch 313639 = true := by decide +kernel
theorem scan343669 : batch 343669 = true := by decide +kernel
theorem scan373699 : batch 373699 = true := by decide +kernel
theorem scan463789 : batch 463789 = true := by decide +kernel
theorem scan493819 : batch 493819 = true := by decide +kernel
theorem scan45679 : batch 45679 = true := by decide +kernel
theorem scan135769 : batch 135769 = true := by decide +kernel
theorem scan195829 : batch 195829 = true := by decide +kernel
theorem scan225859 : batch 225859 = true := by decide +kernel
theorem scan255889 : batch 255889 = true := by decide +kernel
theorem scan345979 : batch 345979 = true := by decide +kernel
theorem scan376009 : batch 376009 = true := by decide +kernel
theorem scan406039 : batch 406039 = true := by decide +kernel
theorem scan466099 : batch 466099 = true := by decide +kernel
theorem scan57229 : batch 57229 = true := by decide +kernel
theorem scan117289 : batch 117289 = true := by decide +kernel
theorem scan147319 : batch 147319 = true := by decide +kernel
theorem scan177349 : batch 177349 = true := by decide +kernel
theorem scan267439 : batch 267439 = true := by decide +kernel
theorem scan297469 : batch 297469 = true := by decide +kernel
theorem scan327499 : batch 327499 = true := by decide +kernel
theorem scan387559 : batch 387559 = true := by decide +kernel
theorem scan477649 : batch 477649 = true := by decide +kernel
theorem scan29509 : batch 29509 = true := by decide +kernel
theorem scan59539 : batch 59539 = true := by decide +kernel
theorem scan149629 : batch 149629 = true := by decide +kernel
theorem scan179659 : batch 179659 = true := by decide +kernel
theorem scan209689 : batch 209689 = true := by decide +kernel
theorem scan269749 : batch 269749 = true := by decide +kernel
theorem scan359839 : batch 359839 = true := by decide +kernel
theorem scan449929 : batch 449929 = true := by decide +kernel
theorem scan509989 : batch 509989 = true := by decide +kernel
theorem scan1999 : batch 1999 = true := by decide +kernel
theorem scan92089 : batch 92089 = true := by decide +kernel
theorem scan182179 : batch 182179 = true := by decide +kernel
theorem scan242239 : batch 242239 = true := by decide +kernel
theorem scan272269 : batch 272269 = true := by decide +kernel
theorem scan302299 : batch 302299 = true := by decide +kernel
theorem scan392389 : batch 392389 = true := by decide +kernel
theorem scan422419 : batch 422419 = true := by decide +kernel
theorem scan452449 : batch 452449 = true := by decide +kernel
theorem scan13549 : batch 13549 = true := by decide +kernel
theorem scan103639 : batch 103639 = true := by decide +kernel
theorem scan163699 : batch 163699 = true := by decide +kernel
theorem scan193729 : batch 193729 = true := by decide +kernel
theorem scan223759 : batch 223759 = true := by decide +kernel
theorem scan313849 : batch 313849 = true := by decide +kernel
theorem scan343879 : batch 343879 = true := by decide +kernel
theorem scan373909 : batch 373909 = true := by decide +kernel
theorem scan433969 : batch 433969 = true := by decide +kernel
theorem scan45889 : batch 45889 = true := by decide +kernel
theorem scan75919 : batch 75919 = true := by decide +kernel
theorem scan105949 : batch 105949 = true := by decide +kernel
theorem scan196039 : batch 196039 = true := by decide +kernel
theorem scan226069 : batch 226069 = true := by decide +kernel
theorem scan256099 : batch 256099 = true := by decide +kernel
theorem scan316159 : batch 316159 = true := by decide +kernel
theorem scan406249 : batch 406249 = true := by decide +kernel
theorem scan496339 : batch 496339 = true := by decide +kernel
theorem scan20479 : batch 20479 = true := by decide +kernel
theorem scan80539 : batch 80539 = true := by decide +kernel
theorem scan170629 : batch 170629 = true := by decide +kernel
theorem scan260719 : batch 260719 = true := by decide +kernel
theorem scan320779 : batch 320779 = true := by decide +kernel
theorem scan350809 : batch 350809 = true := by decide +kernel
theorem scan380839 : batch 380839 = true := by decide +kernel
theorem scan470929 : batch 470929 = true := by decide +kernel
theorem scan500959 : batch 500959 = true := by decide +kernel
theorem scan52819 : batch 52819 = true := by decide +kernel
theorem scan142909 : batch 142909 = true := by decide +kernel
theorem scan202969 : batch 202969 = true := by decide +kernel
theorem scan232999 : batch 232999 = true := by decide +kernel
theorem scan263029 : batch 263029 = true := by decide +kernel
theorem scan353119 : batch 353119 = true := by decide +kernel
theorem scan383149 : batch 383149 = true := by decide +kernel
theorem scan413179 : batch 413179 = true := by decide +kernel
theorem scan473239 : batch 473239 = true := by decide +kernel
theorem scan25099 : batch 25099 = true := by decide +kernel
theorem scan85159 : batch 85159 = true := by decide +kernel
theorem scan115189 : batch 115189 = true := by decide +kernel
theorem scan145219 : batch 145219 = true := by decide +kernel
theorem scan235309 : batch 235309 = true := by decide +kernel
theorem scan265339 : batch 265339 = true := by decide +kernel
theorem scan295369 : batch 295369 = true := by decide +kernel
theorem scan355429 : batch 355429 = true := by decide +kernel
theorem scan445519 : batch 445519 = true := by decide +kernel
theorem scan29719 : batch 29719 = true := by decide +kernel
theorem scan59749 : batch 59749 = true := by decide +kernel
theorem scan119809 : batch 119809 = true := by decide +kernel
theorem scan209899 : batch 209899 = true := by decide +kernel
theorem scan299989 : batch 299989 = true := by decide +kernel
theorem scan360049 : batch 360049 = true := by decide +kernel
theorem scan390079 : batch 390079 = true := by decide +kernel
theorem scan420109 : batch 420109 = true := by decide +kernel
theorem scan510199 : batch 510199 = true := by decide +kernel

theorem checked : complete 109 = true := by
  unfold complete
  rw [expand]
  exact cons scan2419 (cons scan92509 (cons scan122539 (cons scan152569 (
    cons scan212629 (cons scan302719 (cons scan392809 (cons scan452869 (
    cons scan482899 (cons scan4729 (cons scan34759 (cons scan94819 (
    cons scan184909 (cons scan274999 (cons scan335059 (cons scan365089 (
    cons scan395119 (cons scan485209 (cons scan16279 (cons scan106369 (
    cons scan196459 (cons scan256519 (cons scan286549 (cons scan316579 (
    cons scan406669 (cons scan436699 (cons scan466729 (cons scan78649 (
    cons scan138709 (cons scan168739 (cons scan198769 (cons scan288859 (
    cons scan318889 (cons scan348919 (cons scan408979 (cons scan499069 (
    cons scan53239 (cons scan83269 (cons scan113299 (cons scan173359 (
    cons scan263449 (cons scan353539 (cons scan413599 (cons scan443629 (
    cons scan473659 (cons scan55549 (cons scan145639 (cons scan235729 (
    cons scan295789 (cons scan325819 (cons scan355849 (cons scan445939 (
    cons scan475969 (cons scan505999 (cons scan27829 (cons scan117919 (
    cons scan177979 (cons scan208009 (cons scan238039 (cons scan328129 (
    cons scan358159 (cons scan388189 (cons scan448249 (cons scan2629 (
    cons scan62689 (cons scan152779 (cons scan242869 (cons scan302929 (
    cons scan332959 (cons scan362989 (cons scan453079 (cons scan483109 (
    cons scan34969 (cons scan125059 (cons scan185119 (cons scan215149 (
    cons scan245179 (cons scan335269 (cons scan365299 (cons scan395329 (
    cons scan455389 (cons scan9559 (cons scan99649 (cons scan129679 (
    cons scan159709 (cons scan219769 (cons scan309859 (cons scan399949 (
    cons scan460009 (cons scan490039 (cons scan11869 (cons scan41899 (
    cons scan101959 (cons scan192049 (cons scan282139 (cons scan342199 (
    cons scan372229 (cons scan402259 (cons scan492349 (cons scan74239 (
    cons scan164329 (cons scan224389 (cons scan254419 (cons scan284449 (
    cons scan374539 (cons scan404569 (cons scan434599 (cons scan494659 (
    cons scan18799 (cons scan48829 (cons scan138919 (cons scan168949 (
    cons scan198979 (cons scan259039 (cons scan349129 (cons scan439219 (
    cons scan499279 (cons scan21109 (cons scan51139 (cons scan81169 (
    cons scan141229 (cons scan231319 (cons scan321409 (cons scan381469 (
    cons scan411499 (cons scan441529 (cons scan35389 (cons scan65419 (
    cons scan95449 (cons scan155509 (cons scan245599 (cons scan335689 (
    cons scan395749 (cons scan425779 (cons scan455809 (cons scan37699 (
    cons scan127789 (cons scan217879 (cons scan277939 (cons scan307969 (
    cons scan337999 (cons scan428089 (cons scan458119 (cons scan488149 (
    cons scan42319 (cons scan72349 (cons scan102379 (cons scan192469 (
    cons scan222499 (cons scan252529 (cons scan312589 (cons scan402679 (
    cons scan492769 (cons scan74659 (cons scan104689 (cons scan134719 (
    cons scan194779 (cons scan284869 (cons scan374959 (cons scan435019 (
    cons scan465049 (cons scan495079 (cons scan16909 (cons scan76969 (
    cons scan167059 (cons scan257149 (cons scan317209 (cons scan347239 (
    cons scan377269 (cons scan467359 (cons scan497389 (cons scan21529 (
    cons scan81589 (cons scan111619 (cons scan141649 (cons scan231739 (
    cons scan261769 (cons scan291799 (cons scan351859 (cons scan441949 (
    cons scan23839 (cons scan113929 (cons scan143959 (cons scan173989 (
    cons scan234049 (cons scan324139 (cons scan414229 (cons scan474289 (
    cons scan504319 (cons scan10819 (cons scan70879 (cons scan100909 (
    cons scan130939 (cons scan221029 (cons scan251059 (cons scan281089 (
    cons scan341149 (cons scan431239 (cons scan13129 (cons scan103219 (
    cons scan133249 (cons scan163279 (cons scan223339 (cons scan313429 (
    cons scan403519 (cons scan463579 (cons scan493609 (cons scan77809 (
    cons scan167899 (cons scan227959 (cons scan257989 (cons scan288019 (
    cons scan378109 (cons scan408139 (cons scan438169 (cons scan498229 (
    cons scan50089 (cons scan110149 (cons scan140179 (cons scan170209 (
    cons scan260299 (cons scan290329 (cons scan320359 (cons scan380419 (
    cons scan470509 (cons scan22369 (cons scan52399 (cons scan142489 (
    cons scan172519 (cons scan202549 (cons scan262609 (cons scan352699 (
    cons scan442789 (cons scan502849 (cons scan26989 (cons scan117079 (
    cons scan207169 (cons scan267229 (cons scan297259 (cons scan327289 (
    cons scan417379 (cons scan447409 (cons scan477439 (cons scan89359 (
    cons scan149419 (cons scan179449 (cons scan209479 (cons scan299569 (
    cons scan329599 (cons scan359629 (cons scan419689 (cons scan509779 (
    cons scan34129 (cons scan124219 (cons scan214309 (cons scan274369 (
    cons scan304399 (cons scan334429 (cons scan424519 (cons scan454549 (
    cons scan484579 (cons scan6409 (cons scan96499 (cons scan156559 (
    cons scan186589 (cons scan216619 (cons scan306709 (cons scan336739 (
    cons scan366769 (cons scan426829 (cons scan38749 (cons scan68779 (
    cons scan98809 (cons scan188899 (cons scan218929 (cons scan248959 (
    cons scan309019 (cons scan399109 (cons scan489199 (cons scan13339 (
    cons scan73399 (cons scan163489 (cons scan253579 (cons scan313639 (
    cons scan343669 (cons scan373699 (cons scan463789 (cons scan493819 (
    cons scan45679 (cons scan135769 (cons scan195829 (cons scan225859 (
    cons scan255889 (cons scan345979 (cons scan376009 (cons scan406039 (
    cons scan466099 (cons scan57229 (cons scan117289 (cons scan147319 (
    cons scan177349 (cons scan267439 (cons scan297469 (cons scan327499 (
    cons scan387559 (cons scan477649 (cons scan29509 (cons scan59539 (
    cons scan149629 (cons scan179659 (cons scan209689 (cons scan269749 (
    cons scan359839 (cons scan449929 (cons scan509989 (cons scan1999 (
    cons scan92089 (cons scan182179 (cons scan242239 (cons scan272269 (
    cons scan302299 (cons scan392389 (cons scan422419 (cons scan452449 (
    cons scan13549 (cons scan103639 (cons scan163699 (cons scan193729 (
    cons scan223759 (cons scan313849 (cons scan343879 (cons scan373909 (
    cons scan433969 (cons scan45889 (cons scan75919 (cons scan105949 (
    cons scan196039 (cons scan226069 (cons scan256099 (cons scan316159 (
    cons scan406249 (cons scan496339 (cons scan20479 (cons scan80539 (
    cons scan170629 (cons scan260719 (cons scan320779 (cons scan350809 (
    cons scan380839 (cons scan470929 (cons scan500959 (cons scan52819 (
    cons scan142909 (cons scan202969 (cons scan232999 (cons scan263029 (
    cons scan353119 (cons scan383149 (cons scan413179 (cons scan473239 (
    cons scan25099 (cons scan85159 (cons scan115189 (cons scan145219 (
    cons scan235309 (cons scan265339 (cons scan295369 (cons scan355429 (
    cons scan445519 (cons scan29719 (cons scan59749 (cons scan119809 (
    cons scan209899 (cons scan299989 (cons scan360049 (cons scan390079 (
    cons scan420109 (cons scan510199 (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Oct.Shift.Sweep.B109
