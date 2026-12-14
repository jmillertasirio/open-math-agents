import Bands

/-! Finite sieve for eligible integers congruent to 169 modulo 210. -/

namespace Oct.Shift.Sweep.B169

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem expand : run front 210 169 =
    [589,60649,150739,240829,300889,330919,360949,451039,481069,32929,123019,183079,213109,243139,333229,363259,393289,453349,5209,65269,95299,125329,215419,245449,275479,335539,425629,9829,39859,99919,190009,280099,340159,370189,400219,490309,72199,162289,222349,252379,282409,372499,402529,432559,492619,83749,143809,173839,203869,293959,323989,354019,414079,504169,25999,56029,86059,176149,206179,236209,296269,386359,476449,40069,130159,190219,220249,250279,340369,370399,400429,460489,12349,72409,102439,132469,222559,252589,282619,342679,432769,16969,46999,107059,197149,287239,347299,377329,407359,497449,79339,169429,229489,259519,289549,379639,409669,439699,499759,51619,111679,141709,171739,261829,291859,321889,381949,472039,26209,56239,86269,146329,236419,326509,386569,416599,446629,28519,118609,208699,268759,298789,328819,418909,448939,478969,33349,63379,93409,153469,243559,333649,393709,423739,453769,35659,125749,215839,275899,305929,335959,426049,456079,486109,7939,98029,158089,188119,218149,308239,338269,368299,428359,72619,102649,132679,192739,282829,372919,432979,463009,493039,14869,74929,165019,255109,315169,345199,375229,465319,495349,86479,176569,236629,266659,296689,386779,416809,446839,506899,58759,118819,148849,178879,268969,298999,329029,389089,479179,61489,151579,211639,241669,271699,361789,391819,421849,481909,6049,36079,126169,156199,186229,246289,336379,426469,486529,8359,38389,68419,128479,218569,308659,368719,398749,428779,10669,100759,190849,250909,280939,310969,401059,431089,461119,15289,45319,75349,165439,195469,225499,285559,375649,465739,47629,77659,107689,167749,257839,347929,407989,438019,468049,29149,89209,179299,269389,329449,359479,389509,479599,509629,1639,61699,91729,121759,211849,241879,271909,331969,422059,3949,94039,124069,154099,214159,304249,394339,454399,484429,15499,45529,75559,135619,225709,315799,375859,405889,435919,17809,107899,197989,258049,288079,318109,408199,438229,468259,22429,52459,82489,172579,202609,232639,292699,382789,472879,54769,84799,114829,174889,264979,355069,415129,445159,475189,57079,147169,237259,297319,327349,357379,447469,477499,507529,4369,94459,154519,184549,214579,304669,334699,364729,424789,36709,66739,96769,186859,216889,246919,306979,397069,487159,18229,108319,138349,168379,228439,318529,408619,468679,498709,20539,50569,110629,200719,290809,350869,380899,410929,501019,55189,115249,145279,175309,265399,295429,325459,385519,475609,27469,57499,147589,177619,207649,267709,357799,447889,507949,29779,59809,89839,149899,239989,330079,390139,420169,450199] := by decide +kernel

theorem scan589 : batch 589 = true := by decide +kernel
theorem scan60649 : batch 60649 = true := by decide +kernel
theorem scan150739 : batch 150739 = true := by decide +kernel
theorem scan240829 : batch 240829 = true := by decide +kernel
theorem scan300889 : batch 300889 = true := by decide +kernel
theorem scan330919 : batch 330919 = true := by decide +kernel
theorem scan360949 : batch 360949 = true := by decide +kernel
theorem scan451039 : batch 451039 = true := by decide +kernel
theorem scan481069 : batch 481069 = true := by decide +kernel
theorem scan32929 : batch 32929 = true := by decide +kernel
theorem scan123019 : batch 123019 = true := by decide +kernel
theorem scan183079 : batch 183079 = true := by decide +kernel
theorem scan213109 : batch 213109 = true := by decide +kernel
theorem scan243139 : batch 243139 = true := by decide +kernel
theorem scan333229 : batch 333229 = true := by decide +kernel
theorem scan363259 : batch 363259 = true := by decide +kernel
theorem scan393289 : batch 393289 = true := by decide +kernel
theorem scan453349 : batch 453349 = true := by decide +kernel
theorem scan5209 : batch 5209 = true := by decide +kernel
theorem scan65269 : batch 65269 = true := by decide +kernel
theorem scan95299 : batch 95299 = true := by decide +kernel
theorem scan125329 : batch 125329 = true := by decide +kernel
theorem scan215419 : batch 215419 = true := by decide +kernel
theorem scan245449 : batch 245449 = true := by decide +kernel
theorem scan275479 : batch 275479 = true := by decide +kernel
theorem scan335539 : batch 335539 = true := by decide +kernel
theorem scan425629 : batch 425629 = true := by decide +kernel
theorem scan9829 : batch 9829 = true := by decide +kernel
theorem scan39859 : batch 39859 = true := by decide +kernel
theorem scan99919 : batch 99919 = true := by decide +kernel
theorem scan190009 : batch 190009 = true := by decide +kernel
theorem scan280099 : batch 280099 = true := by decide +kernel
theorem scan340159 : batch 340159 = true := by decide +kernel
theorem scan370189 : batch 370189 = true := by decide +kernel
theorem scan400219 : batch 400219 = true := by decide +kernel
theorem scan490309 : batch 490309 = true := by decide +kernel
theorem scan72199 : batch 72199 = true := by decide +kernel
theorem scan162289 : batch 162289 = true := by decide +kernel
theorem scan222349 : batch 222349 = true := by decide +kernel
theorem scan252379 : batch 252379 = true := by decide +kernel
theorem scan282409 : batch 282409 = true := by decide +kernel
theorem scan372499 : batch 372499 = true := by decide +kernel
theorem scan402529 : batch 402529 = true := by decide +kernel
theorem scan432559 : batch 432559 = true := by decide +kernel
theorem scan492619 : batch 492619 = true := by decide +kernel
theorem scan83749 : batch 83749 = true := by decide +kernel
theorem scan143809 : batch 143809 = true := by decide +kernel
theorem scan173839 : batch 173839 = true := by decide +kernel
theorem scan203869 : batch 203869 = true := by decide +kernel
theorem scan293959 : batch 293959 = true := by decide +kernel
theorem scan323989 : batch 323989 = true := by decide +kernel
theorem scan354019 : batch 354019 = true := by decide +kernel
theorem scan414079 : batch 414079 = true := by decide +kernel
theorem scan504169 : batch 504169 = true := by decide +kernel
theorem scan25999 : batch 25999 = true := by decide +kernel
theorem scan56029 : batch 56029 = true := by decide +kernel
theorem scan86059 : batch 86059 = true := by decide +kernel
theorem scan176149 : batch 176149 = true := by decide +kernel
theorem scan206179 : batch 206179 = true := by decide +kernel
theorem scan236209 : batch 236209 = true := by decide +kernel
theorem scan296269 : batch 296269 = true := by decide +kernel
theorem scan386359 : batch 386359 = true := by decide +kernel
theorem scan476449 : batch 476449 = true := by decide +kernel
theorem scan40069 : batch 40069 = true := by decide +kernel
theorem scan130159 : batch 130159 = true := by decide +kernel
theorem scan190219 : batch 190219 = true := by decide +kernel
theorem scan220249 : batch 220249 = true := by decide +kernel
theorem scan250279 : batch 250279 = true := by decide +kernel
theorem scan340369 : batch 340369 = true := by decide +kernel
theorem scan370399 : batch 370399 = true := by decide +kernel
theorem scan400429 : batch 400429 = true := by decide +kernel
theorem scan460489 : batch 460489 = true := by decide +kernel
theorem scan12349 : batch 12349 = true := by decide +kernel
theorem scan72409 : batch 72409 = true := by decide +kernel
theorem scan102439 : batch 102439 = true := by decide +kernel
theorem scan132469 : batch 132469 = true := by decide +kernel
theorem scan222559 : batch 222559 = true := by decide +kernel
theorem scan252589 : batch 252589 = true := by decide +kernel
theorem scan282619 : batch 282619 = true := by decide +kernel
theorem scan342679 : batch 342679 = true := by decide +kernel
theorem scan432769 : batch 432769 = true := by decide +kernel
theorem scan16969 : batch 16969 = true := by decide +kernel
theorem scan46999 : batch 46999 = true := by decide +kernel
theorem scan107059 : batch 107059 = true := by decide +kernel
theorem scan197149 : batch 197149 = true := by decide +kernel
theorem scan287239 : batch 287239 = true := by decide +kernel
theorem scan347299 : batch 347299 = true := by decide +kernel
theorem scan377329 : batch 377329 = true := by decide +kernel
theorem scan407359 : batch 407359 = true := by decide +kernel
theorem scan497449 : batch 497449 = true := by decide +kernel
theorem scan79339 : batch 79339 = true := by decide +kernel
theorem scan169429 : batch 169429 = true := by decide +kernel
theorem scan229489 : batch 229489 = true := by decide +kernel
theorem scan259519 : batch 259519 = true := by decide +kernel
theorem scan289549 : batch 289549 = true := by decide +kernel
theorem scan379639 : batch 379639 = true := by decide +kernel
theorem scan409669 : batch 409669 = true := by decide +kernel
theorem scan439699 : batch 439699 = true := by decide +kernel
theorem scan499759 : batch 499759 = true := by decide +kernel
theorem scan51619 : batch 51619 = true := by decide +kernel
theorem scan111679 : batch 111679 = true := by decide +kernel
theorem scan141709 : batch 141709 = true := by decide +kernel
theorem scan171739 : batch 171739 = true := by decide +kernel
theorem scan261829 : batch 261829 = true := by decide +kernel
theorem scan291859 : batch 291859 = true := by decide +kernel
theorem scan321889 : batch 321889 = true := by decide +kernel
theorem scan381949 : batch 381949 = true := by decide +kernel
theorem scan472039 : batch 472039 = true := by decide +kernel
theorem scan26209 : batch 26209 = true := by decide +kernel
theorem scan56239 : batch 56239 = true := by decide +kernel
theorem scan86269 : batch 86269 = true := by decide +kernel
theorem scan146329 : batch 146329 = true := by decide +kernel
theorem scan236419 : batch 236419 = true := by decide +kernel
theorem scan326509 : batch 326509 = true := by decide +kernel
theorem scan386569 : batch 386569 = true := by decide +kernel
theorem scan416599 : batch 416599 = true := by decide +kernel
theorem scan446629 : batch 446629 = true := by decide +kernel
theorem scan28519 : batch 28519 = true := by decide +kernel
theorem scan118609 : batch 118609 = true := by decide +kernel
theorem scan208699 : batch 208699 = true := by decide +kernel
theorem scan268759 : batch 268759 = true := by decide +kernel
theorem scan298789 : batch 298789 = true := by decide +kernel
theorem scan328819 : batch 328819 = true := by decide +kernel
theorem scan418909 : batch 418909 = true := by decide +kernel
theorem scan448939 : batch 448939 = true := by decide +kernel
theorem scan478969 : batch 478969 = true := by decide +kernel
theorem scan33349 : batch 33349 = true := by decide +kernel
theorem scan63379 : batch 63379 = true := by decide +kernel
theorem scan93409 : batch 93409 = true := by decide +kernel
theorem scan153469 : batch 153469 = true := by decide +kernel
theorem scan243559 : batch 243559 = true := by decide +kernel
theorem scan333649 : batch 333649 = true := by decide +kernel
theorem scan393709 : batch 393709 = true := by decide +kernel
theorem scan423739 : batch 423739 = true := by decide +kernel
theorem scan453769 : batch 453769 = true := by decide +kernel
theorem scan35659 : batch 35659 = true := by decide +kernel
theorem scan125749 : batch 125749 = true := by decide +kernel
theorem scan215839 : batch 215839 = true := by decide +kernel
theorem scan275899 : batch 275899 = true := by decide +kernel
theorem scan305929 : batch 305929 = true := by decide +kernel
theorem scan335959 : batch 335959 = true := by decide +kernel
theorem scan426049 : batch 426049 = true := by decide +kernel
theorem scan456079 : batch 456079 = true := by decide +kernel
theorem scan486109 : batch 486109 = true := by decide +kernel
theorem scan7939 : batch 7939 = true := by decide +kernel
theorem scan98029 : batch 98029 = true := by decide +kernel
theorem scan158089 : batch 158089 = true := by decide +kernel
theorem scan188119 : batch 188119 = true := by decide +kernel
theorem scan218149 : batch 218149 = true := by decide +kernel
theorem scan308239 : batch 308239 = true := by decide +kernel
theorem scan338269 : batch 338269 = true := by decide +kernel
theorem scan368299 : batch 368299 = true := by decide +kernel
theorem scan428359 : batch 428359 = true := by decide +kernel
theorem scan72619 : batch 72619 = true := by decide +kernel
theorem scan102649 : batch 102649 = true := by decide +kernel
theorem scan132679 : batch 132679 = true := by decide +kernel
theorem scan192739 : batch 192739 = true := by decide +kernel
theorem scan282829 : batch 282829 = true := by decide +kernel
theorem scan372919 : batch 372919 = true := by decide +kernel
theorem scan432979 : batch 432979 = true := by decide +kernel
theorem scan463009 : batch 463009 = true := by decide +kernel
theorem scan493039 : batch 493039 = true := by decide +kernel
theorem scan14869 : batch 14869 = true := by decide +kernel
theorem scan74929 : batch 74929 = true := by decide +kernel
theorem scan165019 : batch 165019 = true := by decide +kernel
theorem scan255109 : batch 255109 = true := by decide +kernel
theorem scan315169 : batch 315169 = true := by decide +kernel
theorem scan345199 : batch 345199 = true := by decide +kernel
theorem scan375229 : batch 375229 = true := by decide +kernel
theorem scan465319 : batch 465319 = true := by decide +kernel
theorem scan495349 : batch 495349 = true := by decide +kernel
theorem scan86479 : batch 86479 = true := by decide +kernel
theorem scan176569 : batch 176569 = true := by decide +kernel
theorem scan236629 : batch 236629 = true := by decide +kernel
theorem scan266659 : batch 266659 = true := by decide +kernel
theorem scan296689 : batch 296689 = true := by decide +kernel
theorem scan386779 : batch 386779 = true := by decide +kernel
theorem scan416809 : batch 416809 = true := by decide +kernel
theorem scan446839 : batch 446839 = true := by decide +kernel
theorem scan506899 : batch 506899 = true := by decide +kernel
theorem scan58759 : batch 58759 = true := by decide +kernel
theorem scan118819 : batch 118819 = true := by decide +kernel
theorem scan148849 : batch 148849 = true := by decide +kernel
theorem scan178879 : batch 178879 = true := by decide +kernel
theorem scan268969 : batch 268969 = true := by decide +kernel
theorem scan298999 : batch 298999 = true := by decide +kernel
theorem scan329029 : batch 329029 = true := by decide +kernel
theorem scan389089 : batch 389089 = true := by decide +kernel
theorem scan479179 : batch 479179 = true := by decide +kernel
theorem scan61489 : batch 61489 = true := by decide +kernel
theorem scan151579 : batch 151579 = true := by decide +kernel
theorem scan211639 : batch 211639 = true := by decide +kernel
theorem scan241669 : batch 241669 = true := by decide +kernel
theorem scan271699 : batch 271699 = true := by decide +kernel
theorem scan361789 : batch 361789 = true := by decide +kernel
theorem scan391819 : batch 391819 = true := by decide +kernel
theorem scan421849 : batch 421849 = true := by decide +kernel
theorem scan481909 : batch 481909 = true := by decide +kernel
theorem scan6049 : batch 6049 = true := by decide +kernel
theorem scan36079 : batch 36079 = true := by decide +kernel
theorem scan126169 : batch 126169 = true := by decide +kernel
theorem scan156199 : batch 156199 = true := by decide +kernel
theorem scan186229 : batch 186229 = true := by decide +kernel
theorem scan246289 : batch 246289 = true := by decide +kernel
theorem scan336379 : batch 336379 = true := by decide +kernel
theorem scan426469 : batch 426469 = true := by decide +kernel
theorem scan486529 : batch 486529 = true := by decide +kernel
theorem scan8359 : batch 8359 = true := by decide +kernel
theorem scan38389 : batch 38389 = true := by decide +kernel
theorem scan68419 : batch 68419 = true := by decide +kernel
theorem scan128479 : batch 128479 = true := by decide +kernel
theorem scan218569 : batch 218569 = true := by decide +kernel
theorem scan308659 : batch 308659 = true := by decide +kernel
theorem scan368719 : batch 368719 = true := by decide +kernel
theorem scan398749 : batch 398749 = true := by decide +kernel
theorem scan428779 : batch 428779 = true := by decide +kernel
theorem scan10669 : batch 10669 = true := by decide +kernel
theorem scan100759 : batch 100759 = true := by decide +kernel
theorem scan190849 : batch 190849 = true := by decide +kernel
theorem scan250909 : batch 250909 = true := by decide +kernel
theorem scan280939 : batch 280939 = true := by decide +kernel
theorem scan310969 : batch 310969 = true := by decide +kernel
theorem scan401059 : batch 401059 = true := by decide +kernel
theorem scan431089 : batch 431089 = true := by decide +kernel
theorem scan461119 : batch 461119 = true := by decide +kernel
theorem scan15289 : batch 15289 = true := by decide +kernel
theorem scan45319 : batch 45319 = true := by decide +kernel
theorem scan75349 : batch 75349 = true := by decide +kernel
theorem scan165439 : batch 165439 = true := by decide +kernel
theorem scan195469 : batch 195469 = true := by decide +kernel
theorem scan225499 : batch 225499 = true := by decide +kernel
theorem scan285559 : batch 285559 = true := by decide +kernel
theorem scan375649 : batch 375649 = true := by decide +kernel
theorem scan465739 : batch 465739 = true := by decide +kernel
theorem scan47629 : batch 47629 = true := by decide +kernel
theorem scan77659 : batch 77659 = true := by decide +kernel
theorem scan107689 : batch 107689 = true := by decide +kernel
theorem scan167749 : batch 167749 = true := by decide +kernel
theorem scan257839 : batch 257839 = true := by decide +kernel
theorem scan347929 : batch 347929 = true := by decide +kernel
theorem scan407989 : batch 407989 = true := by decide +kernel
theorem scan438019 : batch 438019 = true := by decide +kernel
theorem scan468049 : batch 468049 = true := by decide +kernel
theorem scan29149 : batch 29149 = true := by decide +kernel
theorem scan89209 : batch 89209 = true := by decide +kernel
theorem scan179299 : batch 179299 = true := by decide +kernel
theorem scan269389 : batch 269389 = true := by decide +kernel
theorem scan329449 : batch 329449 = true := by decide +kernel
theorem scan359479 : batch 359479 = true := by decide +kernel
theorem scan389509 : batch 389509 = true := by decide +kernel
theorem scan479599 : batch 479599 = true := by decide +kernel
theorem scan509629 : batch 509629 = true := by decide +kernel
theorem scan1639 : batch 1639 = true := by decide +kernel
theorem scan61699 : batch 61699 = true := by decide +kernel
theorem scan91729 : batch 91729 = true := by decide +kernel
theorem scan121759 : batch 121759 = true := by decide +kernel
theorem scan211849 : batch 211849 = true := by decide +kernel
theorem scan241879 : batch 241879 = true := by decide +kernel
theorem scan271909 : batch 271909 = true := by decide +kernel
theorem scan331969 : batch 331969 = true := by decide +kernel
theorem scan422059 : batch 422059 = true := by decide +kernel
theorem scan3949 : batch 3949 = true := by decide +kernel
theorem scan94039 : batch 94039 = true := by decide +kernel
theorem scan124069 : batch 124069 = true := by decide +kernel
theorem scan154099 : batch 154099 = true := by decide +kernel
theorem scan214159 : batch 214159 = true := by decide +kernel
theorem scan304249 : batch 304249 = true := by decide +kernel
theorem scan394339 : batch 394339 = true := by decide +kernel
theorem scan454399 : batch 454399 = true := by decide +kernel
theorem scan484429 : batch 484429 = true := by decide +kernel
theorem scan15499 : batch 15499 = true := by decide +kernel
theorem scan45529 : batch 45529 = true := by decide +kernel
theorem scan75559 : batch 75559 = true := by decide +kernel
theorem scan135619 : batch 135619 = true := by decide +kernel
theorem scan225709 : batch 225709 = true := by decide +kernel
theorem scan315799 : batch 315799 = true := by decide +kernel
theorem scan375859 : batch 375859 = true := by decide +kernel
theorem scan405889 : batch 405889 = true := by decide +kernel
theorem scan435919 : batch 435919 = true := by decide +kernel
theorem scan17809 : batch 17809 = true := by decide +kernel
theorem scan107899 : batch 107899 = true := by decide +kernel
theorem scan197989 : batch 197989 = true := by decide +kernel
theorem scan258049 : batch 258049 = true := by decide +kernel
theorem scan288079 : batch 288079 = true := by decide +kernel
theorem scan318109 : batch 318109 = true := by decide +kernel
theorem scan408199 : batch 408199 = true := by decide +kernel
theorem scan438229 : batch 438229 = true := by decide +kernel
theorem scan468259 : batch 468259 = true := by decide +kernel
theorem scan22429 : batch 22429 = true := by decide +kernel
theorem scan52459 : batch 52459 = true := by decide +kernel
theorem scan82489 : batch 82489 = true := by decide +kernel
theorem scan172579 : batch 172579 = true := by decide +kernel
theorem scan202609 : batch 202609 = true := by decide +kernel
theorem scan232639 : batch 232639 = true := by decide +kernel
theorem scan292699 : batch 292699 = true := by decide +kernel
theorem scan382789 : batch 382789 = true := by decide +kernel
theorem scan472879 : batch 472879 = true := by decide +kernel
theorem scan54769 : batch 54769 = true := by decide +kernel
theorem scan84799 : batch 84799 = true := by decide +kernel
theorem scan114829 : batch 114829 = true := by decide +kernel
theorem scan174889 : batch 174889 = true := by decide +kernel
theorem scan264979 : batch 264979 = true := by decide +kernel
theorem scan355069 : batch 355069 = true := by decide +kernel
theorem scan415129 : batch 415129 = true := by decide +kernel
theorem scan445159 : batch 445159 = true := by decide +kernel
theorem scan475189 : batch 475189 = true := by decide +kernel
theorem scan57079 : batch 57079 = true := by decide +kernel
theorem scan147169 : batch 147169 = true := by decide +kernel
theorem scan237259 : batch 237259 = true := by decide +kernel
theorem scan297319 : batch 297319 = true := by decide +kernel
theorem scan327349 : batch 327349 = true := by decide +kernel
theorem scan357379 : batch 357379 = true := by decide +kernel
theorem scan447469 : batch 447469 = true := by decide +kernel
theorem scan477499 : batch 477499 = true := by decide +kernel
theorem scan507529 : batch 507529 = true := by decide +kernel
theorem scan4369 : batch 4369 = true := by decide +kernel
theorem scan94459 : batch 94459 = true := by decide +kernel
theorem scan154519 : batch 154519 = true := by decide +kernel
theorem scan184549 : batch 184549 = true := by decide +kernel
theorem scan214579 : batch 214579 = true := by decide +kernel
theorem scan304669 : batch 304669 = true := by decide +kernel
theorem scan334699 : batch 334699 = true := by decide +kernel
theorem scan364729 : batch 364729 = true := by decide +kernel
theorem scan424789 : batch 424789 = true := by decide +kernel
theorem scan36709 : batch 36709 = true := by decide +kernel
theorem scan66739 : batch 66739 = true := by decide +kernel
theorem scan96769 : batch 96769 = true := by decide +kernel
theorem scan186859 : batch 186859 = true := by decide +kernel
theorem scan216889 : batch 216889 = true := by decide +kernel
theorem scan246919 : batch 246919 = true := by decide +kernel
theorem scan306979 : batch 306979 = true := by decide +kernel
theorem scan397069 : batch 397069 = true := by decide +kernel
theorem scan487159 : batch 487159 = true := by decide +kernel
theorem scan18229 : batch 18229 = true := by decide +kernel
theorem scan108319 : batch 108319 = true := by decide +kernel
theorem scan138349 : batch 138349 = true := by decide +kernel
theorem scan168379 : batch 168379 = true := by decide +kernel
theorem scan228439 : batch 228439 = true := by decide +kernel
theorem scan318529 : batch 318529 = true := by decide +kernel
theorem scan408619 : batch 408619 = true := by decide +kernel
theorem scan468679 : batch 468679 = true := by decide +kernel
theorem scan498709 : batch 498709 = true := by decide +kernel
theorem scan20539 : batch 20539 = true := by decide +kernel
theorem scan50569 : batch 50569 = true := by decide +kernel
theorem scan110629 : batch 110629 = true := by decide +kernel
theorem scan200719 : batch 200719 = true := by decide +kernel
theorem scan290809 : batch 290809 = true := by decide +kernel
theorem scan350869 : batch 350869 = true := by decide +kernel
theorem scan380899 : batch 380899 = true := by decide +kernel
theorem scan410929 : batch 410929 = true := by decide +kernel
theorem scan501019 : batch 501019 = true := by decide +kernel
theorem scan55189 : batch 55189 = true := by decide +kernel
theorem scan115249 : batch 115249 = true := by decide +kernel
theorem scan145279 : batch 145279 = true := by decide +kernel
theorem scan175309 : batch 175309 = true := by decide +kernel
theorem scan265399 : batch 265399 = true := by decide +kernel
theorem scan295429 : batch 295429 = true := by decide +kernel
theorem scan325459 : batch 325459 = true := by decide +kernel
theorem scan385519 : batch 385519 = true := by decide +kernel
theorem scan475609 : batch 475609 = true := by decide +kernel
theorem scan27469 : batch 27469 = true := by decide +kernel
theorem scan57499 : batch 57499 = true := by decide +kernel
theorem scan147589 : batch 147589 = true := by decide +kernel
theorem scan177619 : batch 177619 = true := by decide +kernel
theorem scan207649 : batch 207649 = true := by decide +kernel
theorem scan267709 : batch 267709 = true := by decide +kernel
theorem scan357799 : batch 357799 = true := by decide +kernel
theorem scan447889 : batch 447889 = true := by decide +kernel
theorem scan507949 : batch 507949 = true := by decide +kernel
theorem scan29779 : batch 29779 = true := by decide +kernel
theorem scan59809 : batch 59809 = true := by decide +kernel
theorem scan89839 : batch 89839 = true := by decide +kernel
theorem scan149899 : batch 149899 = true := by decide +kernel
theorem scan239989 : batch 239989 = true := by decide +kernel
theorem scan330079 : batch 330079 = true := by decide +kernel
theorem scan390139 : batch 390139 = true := by decide +kernel
theorem scan420169 : batch 420169 = true := by decide +kernel
theorem scan450199 : batch 450199 = true := by decide +kernel

theorem checked : complete 169 = true := by
  unfold complete
  rw [expand]
  exact cons scan589 (cons scan60649 (cons scan150739 (cons scan240829 (
    cons scan300889 (cons scan330919 (cons scan360949 (cons scan451039 (
    cons scan481069 (cons scan32929 (cons scan123019 (cons scan183079 (
    cons scan213109 (cons scan243139 (cons scan333229 (cons scan363259 (
    cons scan393289 (cons scan453349 (cons scan5209 (cons scan65269 (
    cons scan95299 (cons scan125329 (cons scan215419 (cons scan245449 (
    cons scan275479 (cons scan335539 (cons scan425629 (cons scan9829 (
    cons scan39859 (cons scan99919 (cons scan190009 (cons scan280099 (
    cons scan340159 (cons scan370189 (cons scan400219 (cons scan490309 (
    cons scan72199 (cons scan162289 (cons scan222349 (cons scan252379 (
    cons scan282409 (cons scan372499 (cons scan402529 (cons scan432559 (
    cons scan492619 (cons scan83749 (cons scan143809 (cons scan173839 (
    cons scan203869 (cons scan293959 (cons scan323989 (cons scan354019 (
    cons scan414079 (cons scan504169 (cons scan25999 (cons scan56029 (
    cons scan86059 (cons scan176149 (cons scan206179 (cons scan236209 (
    cons scan296269 (cons scan386359 (cons scan476449 (cons scan40069 (
    cons scan130159 (cons scan190219 (cons scan220249 (cons scan250279 (
    cons scan340369 (cons scan370399 (cons scan400429 (cons scan460489 (
    cons scan12349 (cons scan72409 (cons scan102439 (cons scan132469 (
    cons scan222559 (cons scan252589 (cons scan282619 (cons scan342679 (
    cons scan432769 (cons scan16969 (cons scan46999 (cons scan107059 (
    cons scan197149 (cons scan287239 (cons scan347299 (cons scan377329 (
    cons scan407359 (cons scan497449 (cons scan79339 (cons scan169429 (
    cons scan229489 (cons scan259519 (cons scan289549 (cons scan379639 (
    cons scan409669 (cons scan439699 (cons scan499759 (cons scan51619 (
    cons scan111679 (cons scan141709 (cons scan171739 (cons scan261829 (
    cons scan291859 (cons scan321889 (cons scan381949 (cons scan472039 (
    cons scan26209 (cons scan56239 (cons scan86269 (cons scan146329 (
    cons scan236419 (cons scan326509 (cons scan386569 (cons scan416599 (
    cons scan446629 (cons scan28519 (cons scan118609 (cons scan208699 (
    cons scan268759 (cons scan298789 (cons scan328819 (cons scan418909 (
    cons scan448939 (cons scan478969 (cons scan33349 (cons scan63379 (
    cons scan93409 (cons scan153469 (cons scan243559 (cons scan333649 (
    cons scan393709 (cons scan423739 (cons scan453769 (cons scan35659 (
    cons scan125749 (cons scan215839 (cons scan275899 (cons scan305929 (
    cons scan335959 (cons scan426049 (cons scan456079 (cons scan486109 (
    cons scan7939 (cons scan98029 (cons scan158089 (cons scan188119 (
    cons scan218149 (cons scan308239 (cons scan338269 (cons scan368299 (
    cons scan428359 (cons scan72619 (cons scan102649 (cons scan132679 (
    cons scan192739 (cons scan282829 (cons scan372919 (cons scan432979 (
    cons scan463009 (cons scan493039 (cons scan14869 (cons scan74929 (
    cons scan165019 (cons scan255109 (cons scan315169 (cons scan345199 (
    cons scan375229 (cons scan465319 (cons scan495349 (cons scan86479 (
    cons scan176569 (cons scan236629 (cons scan266659 (cons scan296689 (
    cons scan386779 (cons scan416809 (cons scan446839 (cons scan506899 (
    cons scan58759 (cons scan118819 (cons scan148849 (cons scan178879 (
    cons scan268969 (cons scan298999 (cons scan329029 (cons scan389089 (
    cons scan479179 (cons scan61489 (cons scan151579 (cons scan211639 (
    cons scan241669 (cons scan271699 (cons scan361789 (cons scan391819 (
    cons scan421849 (cons scan481909 (cons scan6049 (cons scan36079 (
    cons scan126169 (cons scan156199 (cons scan186229 (cons scan246289 (
    cons scan336379 (cons scan426469 (cons scan486529 (cons scan8359 (
    cons scan38389 (cons scan68419 (cons scan128479 (cons scan218569 (
    cons scan308659 (cons scan368719 (cons scan398749 (cons scan428779 (
    cons scan10669 (cons scan100759 (cons scan190849 (cons scan250909 (
    cons scan280939 (cons scan310969 (cons scan401059 (cons scan431089 (
    cons scan461119 (cons scan15289 (cons scan45319 (cons scan75349 (
    cons scan165439 (cons scan195469 (cons scan225499 (cons scan285559 (
    cons scan375649 (cons scan465739 (cons scan47629 (cons scan77659 (
    cons scan107689 (cons scan167749 (cons scan257839 (cons scan347929 (
    cons scan407989 (cons scan438019 (cons scan468049 (cons scan29149 (
    cons scan89209 (cons scan179299 (cons scan269389 (cons scan329449 (
    cons scan359479 (cons scan389509 (cons scan479599 (cons scan509629 (
    cons scan1639 (cons scan61699 (cons scan91729 (cons scan121759 (
    cons scan211849 (cons scan241879 (cons scan271909 (cons scan331969 (
    cons scan422059 (cons scan3949 (cons scan94039 (cons scan124069 (
    cons scan154099 (cons scan214159 (cons scan304249 (cons scan394339 (
    cons scan454399 (cons scan484429 (cons scan15499 (cons scan45529 (
    cons scan75559 (cons scan135619 (cons scan225709 (cons scan315799 (
    cons scan375859 (cons scan405889 (cons scan435919 (cons scan17809 (
    cons scan107899 (cons scan197989 (cons scan258049 (cons scan288079 (
    cons scan318109 (cons scan408199 (cons scan438229 (cons scan468259 (
    cons scan22429 (cons scan52459 (cons scan82489 (cons scan172579 (
    cons scan202609 (cons scan232639 (cons scan292699 (cons scan382789 (
    cons scan472879 (cons scan54769 (cons scan84799 (cons scan114829 (
    cons scan174889 (cons scan264979 (cons scan355069 (cons scan415129 (
    cons scan445159 (cons scan475189 (cons scan57079 (cons scan147169 (
    cons scan237259 (cons scan297319 (cons scan327349 (cons scan357379 (
    cons scan447469 (cons scan477499 (cons scan507529 (cons scan4369 (
    cons scan94459 (cons scan154519 (cons scan184549 (cons scan214579 (
    cons scan304669 (cons scan334699 (cons scan364729 (cons scan424789 (
    cons scan36709 (cons scan66739 (cons scan96769 (cons scan186859 (
    cons scan216889 (cons scan246919 (cons scan306979 (cons scan397069 (
    cons scan487159 (cons scan18229 (cons scan108319 (cons scan138349 (
    cons scan168379 (cons scan228439 (cons scan318529 (cons scan408619 (
    cons scan468679 (cons scan498709 (cons scan20539 (cons scan50569 (
    cons scan110629 (cons scan200719 (cons scan290809 (cons scan350869 (
    cons scan380899 (cons scan410929 (cons scan501019 (cons scan55189 (
    cons scan115249 (cons scan145279 (cons scan175309 (cons scan265399 (
    cons scan295429 (cons scan325459 (cons scan385519 (cons scan475609 (
    cons scan27469 (cons scan57499 (cons scan147589 (cons scan177619 (
    cons scan207649 (cons scan267709 (cons scan357799 (cons scan447889 (
    cons scan507949 (cons scan29779 (cons scan59809 (cons scan89839 (
    cons scan149899 (cons scan239989 (cons scan330079 (cons scan390139 (
    cons scan420169 (cons scan450199 (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Oct.Shift.Sweep.B169
