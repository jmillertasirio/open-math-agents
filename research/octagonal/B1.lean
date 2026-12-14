import Bands

/-! Finite sieve for eligible integers congruent to 1 modulo 210. -/

namespace Oct.Shift.Sweep.B1

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem expand : run front 210 1 =
    [211,60271,90301,120331,210421,240451,270481,330541,420631,2521,92611,122641,152671,212731,302821,392911,452971,483001,67201,157291,217351,247381,277411,367501,397531,427561,487621,39481,99541,129571,159601,249691,279721,309751,369811,459901,11761,41791,131881,161911,191941,252001,342091,432181,492241,16381,106471,196561,256621,286651,316681,406771,436801,466831,78751,138811,168841,198871,288961,318991,349021,409081,499171,5671,95761,185851,245911,275941,305971,396061,426091,456121,68041,128101,158131,188161,278251,308281,338311,398371,488461,42631,72661,102691,162751,252841,342931,402991,433021,463051,44941,135031,225121,285181,315211,345241,435331,465361,495391,17221,107311,167371,197401,227431,317521,347551,377581,437641,81901,111931,141961,202021,292111,382201,442261,472291,502321,24151,84211,174301,264391,324451,354481,384511,474601,504631,1261,31291,91351,181441,271531,331591,361621,391651,481741,63631,153721,213781,243811,273841,363931,393961,423991,484051,8191,38221,128311,158341,188371,248431,338521,428611,488671,10501,40531,70561,130621,220711,310801,370861,400891,430921,52081,142171,232261,292321,322351,352381,442471,472501,502531,24361,114451,174511,204541,234571,324661,354691,384721,444781,89041,119071,149101,209161,299251,389341,449401,479431,509461,8401,38431,98491,188581,278671,338731,368761,398791,488881,70771,160861,220921,250951,280981,371071,401101,431131,491191,15331,45361,135451,165481,195511,255571,345661,435751,495811,17641,47671,77701,137761,227851,317941,378001,408031,438061,19951,110041,200131,260191,290221,320251,410341,440371,470401,24571,54601,84631,174721,204751,234781,294841,384931,475021,56911,86941,116971,177031,267121,357211,417271,447301,477331,71191,101221,131251,191311,281401,371491,431551,461581,491611,13441,73501,163591,253681,313741,343771,373801,463891,493921,18061,78121,108151,138181,228271,258301,288331,348391,438481,20371,110461,140491,170521,230581,320671,410761,470821,500851,22681,52711,112771,202861,292951,353011,383041,413071,503161,57331,117391,147421,177451,267541,297571,327601,387661,477751,29611,59641,149731,179761,209791,269851,359941,450031,510091,64471,124531,154561,184591,274681,304711,334741,394801,484891,6721,36751,66781,156871,186901,216931,276991,367081,457171,39061,69091,99121,159181,249271,339361,399421,429451,459481,13651,103741,163801,193831,223861,313951,343981,374011,434071,45991,76021,106051,196141,226171,256201,316261,406351,496441,27511,117601,147631,177661,237721,327811,417901,477961,507991,29821,59851,119911,210001,300091,360151,390181,420211,510301] := by decide +kernel

theorem scan211 : batch 211 = true := by decide +kernel
theorem scan60271 : batch 60271 = true := by decide +kernel
theorem scan90301 : batch 90301 = true := by decide +kernel
theorem scan120331 : batch 120331 = true := by decide +kernel
theorem scan210421 : batch 210421 = true := by decide +kernel
theorem scan240451 : batch 240451 = true := by decide +kernel
theorem scan270481 : batch 270481 = true := by decide +kernel
theorem scan330541 : batch 330541 = true := by decide +kernel
theorem scan420631 : batch 420631 = true := by decide +kernel
theorem scan2521 : batch 2521 = true := by decide +kernel
theorem scan92611 : batch 92611 = true := by decide +kernel
theorem scan122641 : batch 122641 = true := by decide +kernel
theorem scan152671 : batch 152671 = true := by decide +kernel
theorem scan212731 : batch 212731 = true := by decide +kernel
theorem scan302821 : batch 302821 = true := by decide +kernel
theorem scan392911 : batch 392911 = true := by decide +kernel
theorem scan452971 : batch 452971 = true := by decide +kernel
theorem scan483001 : batch 483001 = true := by decide +kernel
theorem scan67201 : batch 67201 = true := by decide +kernel
theorem scan157291 : batch 157291 = true := by decide +kernel
theorem scan217351 : batch 217351 = true := by decide +kernel
theorem scan247381 : batch 247381 = true := by decide +kernel
theorem scan277411 : batch 277411 = true := by decide +kernel
theorem scan367501 : batch 367501 = true := by decide +kernel
theorem scan397531 : batch 397531 = true := by decide +kernel
theorem scan427561 : batch 427561 = true := by decide +kernel
theorem scan487621 : batch 487621 = true := by decide +kernel
theorem scan39481 : batch 39481 = true := by decide +kernel
theorem scan99541 : batch 99541 = true := by decide +kernel
theorem scan129571 : batch 129571 = true := by decide +kernel
theorem scan159601 : batch 159601 = true := by decide +kernel
theorem scan249691 : batch 249691 = true := by decide +kernel
theorem scan279721 : batch 279721 = true := by decide +kernel
theorem scan309751 : batch 309751 = true := by decide +kernel
theorem scan369811 : batch 369811 = true := by decide +kernel
theorem scan459901 : batch 459901 = true := by decide +kernel
theorem scan11761 : batch 11761 = true := by decide +kernel
theorem scan41791 : batch 41791 = true := by decide +kernel
theorem scan131881 : batch 131881 = true := by decide +kernel
theorem scan161911 : batch 161911 = true := by decide +kernel
theorem scan191941 : batch 191941 = true := by decide +kernel
theorem scan252001 : batch 252001 = true := by decide +kernel
theorem scan342091 : batch 342091 = true := by decide +kernel
theorem scan432181 : batch 432181 = true := by decide +kernel
theorem scan492241 : batch 492241 = true := by decide +kernel
theorem scan16381 : batch 16381 = true := by decide +kernel
theorem scan106471 : batch 106471 = true := by decide +kernel
theorem scan196561 : batch 196561 = true := by decide +kernel
theorem scan256621 : batch 256621 = true := by decide +kernel
theorem scan286651 : batch 286651 = true := by decide +kernel
theorem scan316681 : batch 316681 = true := by decide +kernel
theorem scan406771 : batch 406771 = true := by decide +kernel
theorem scan436801 : batch 436801 = true := by decide +kernel
theorem scan466831 : batch 466831 = true := by decide +kernel
theorem scan78751 : batch 78751 = true := by decide +kernel
theorem scan138811 : batch 138811 = true := by decide +kernel
theorem scan168841 : batch 168841 = true := by decide +kernel
theorem scan198871 : batch 198871 = true := by decide +kernel
theorem scan288961 : batch 288961 = true := by decide +kernel
theorem scan318991 : batch 318991 = true := by decide +kernel
theorem scan349021 : batch 349021 = true := by decide +kernel
theorem scan409081 : batch 409081 = true := by decide +kernel
theorem scan499171 : batch 499171 = true := by decide +kernel
theorem scan5671 : batch 5671 = true := by decide +kernel
theorem scan95761 : batch 95761 = true := by decide +kernel
theorem scan185851 : batch 185851 = true := by decide +kernel
theorem scan245911 : batch 245911 = true := by decide +kernel
theorem scan275941 : batch 275941 = true := by decide +kernel
theorem scan305971 : batch 305971 = true := by decide +kernel
theorem scan396061 : batch 396061 = true := by decide +kernel
theorem scan426091 : batch 426091 = true := by decide +kernel
theorem scan456121 : batch 456121 = true := by decide +kernel
theorem scan68041 : batch 68041 = true := by decide +kernel
theorem scan128101 : batch 128101 = true := by decide +kernel
theorem scan158131 : batch 158131 = true := by decide +kernel
theorem scan188161 : batch 188161 = true := by decide +kernel
theorem scan278251 : batch 278251 = true := by decide +kernel
theorem scan308281 : batch 308281 = true := by decide +kernel
theorem scan338311 : batch 338311 = true := by decide +kernel
theorem scan398371 : batch 398371 = true := by decide +kernel
theorem scan488461 : batch 488461 = true := by decide +kernel
theorem scan42631 : batch 42631 = true := by decide +kernel
theorem scan72661 : batch 72661 = true := by decide +kernel
theorem scan102691 : batch 102691 = true := by decide +kernel
theorem scan162751 : batch 162751 = true := by decide +kernel
theorem scan252841 : batch 252841 = true := by decide +kernel
theorem scan342931 : batch 342931 = true := by decide +kernel
theorem scan402991 : batch 402991 = true := by decide +kernel
theorem scan433021 : batch 433021 = true := by decide +kernel
theorem scan463051 : batch 463051 = true := by decide +kernel
theorem scan44941 : batch 44941 = true := by decide +kernel
theorem scan135031 : batch 135031 = true := by decide +kernel
theorem scan225121 : batch 225121 = true := by decide +kernel
theorem scan285181 : batch 285181 = true := by decide +kernel
theorem scan315211 : batch 315211 = true := by decide +kernel
theorem scan345241 : batch 345241 = true := by decide +kernel
theorem scan435331 : batch 435331 = true := by decide +kernel
theorem scan465361 : batch 465361 = true := by decide +kernel
theorem scan495391 : batch 495391 = true := by decide +kernel
theorem scan17221 : batch 17221 = true := by decide +kernel
theorem scan107311 : batch 107311 = true := by decide +kernel
theorem scan167371 : batch 167371 = true := by decide +kernel
theorem scan197401 : batch 197401 = true := by decide +kernel
theorem scan227431 : batch 227431 = true := by decide +kernel
theorem scan317521 : batch 317521 = true := by decide +kernel
theorem scan347551 : batch 347551 = true := by decide +kernel
theorem scan377581 : batch 377581 = true := by decide +kernel
theorem scan437641 : batch 437641 = true := by decide +kernel
theorem scan81901 : batch 81901 = true := by decide +kernel
theorem scan111931 : batch 111931 = true := by decide +kernel
theorem scan141961 : batch 141961 = true := by decide +kernel
theorem scan202021 : batch 202021 = true := by decide +kernel
theorem scan292111 : batch 292111 = true := by decide +kernel
theorem scan382201 : batch 382201 = true := by decide +kernel
theorem scan442261 : batch 442261 = true := by decide +kernel
theorem scan472291 : batch 472291 = true := by decide +kernel
theorem scan502321 : batch 502321 = true := by decide +kernel
theorem scan24151 : batch 24151 = true := by decide +kernel
theorem scan84211 : batch 84211 = true := by decide +kernel
theorem scan174301 : batch 174301 = true := by decide +kernel
theorem scan264391 : batch 264391 = true := by decide +kernel
theorem scan324451 : batch 324451 = true := by decide +kernel
theorem scan354481 : batch 354481 = true := by decide +kernel
theorem scan384511 : batch 384511 = true := by decide +kernel
theorem scan474601 : batch 474601 = true := by decide +kernel
theorem scan504631 : batch 504631 = true := by decide +kernel
theorem scan1261 : batch 1261 = true := by decide +kernel
theorem scan31291 : batch 31291 = true := by decide +kernel
theorem scan91351 : batch 91351 = true := by decide +kernel
theorem scan181441 : batch 181441 = true := by decide +kernel
theorem scan271531 : batch 271531 = true := by decide +kernel
theorem scan331591 : batch 331591 = true := by decide +kernel
theorem scan361621 : batch 361621 = true := by decide +kernel
theorem scan391651 : batch 391651 = true := by decide +kernel
theorem scan481741 : batch 481741 = true := by decide +kernel
theorem scan63631 : batch 63631 = true := by decide +kernel
theorem scan153721 : batch 153721 = true := by decide +kernel
theorem scan213781 : batch 213781 = true := by decide +kernel
theorem scan243811 : batch 243811 = true := by decide +kernel
theorem scan273841 : batch 273841 = true := by decide +kernel
theorem scan363931 : batch 363931 = true := by decide +kernel
theorem scan393961 : batch 393961 = true := by decide +kernel
theorem scan423991 : batch 423991 = true := by decide +kernel
theorem scan484051 : batch 484051 = true := by decide +kernel
theorem scan8191 : batch 8191 = true := by decide +kernel
theorem scan38221 : batch 38221 = true := by decide +kernel
theorem scan128311 : batch 128311 = true := by decide +kernel
theorem scan158341 : batch 158341 = true := by decide +kernel
theorem scan188371 : batch 188371 = true := by decide +kernel
theorem scan248431 : batch 248431 = true := by decide +kernel
theorem scan338521 : batch 338521 = true := by decide +kernel
theorem scan428611 : batch 428611 = true := by decide +kernel
theorem scan488671 : batch 488671 = true := by decide +kernel
theorem scan10501 : batch 10501 = true := by decide +kernel
theorem scan40531 : batch 40531 = true := by decide +kernel
theorem scan70561 : batch 70561 = true := by decide +kernel
theorem scan130621 : batch 130621 = true := by decide +kernel
theorem scan220711 : batch 220711 = true := by decide +kernel
theorem scan310801 : batch 310801 = true := by decide +kernel
theorem scan370861 : batch 370861 = true := by decide +kernel
theorem scan400891 : batch 400891 = true := by decide +kernel
theorem scan430921 : batch 430921 = true := by decide +kernel
theorem scan52081 : batch 52081 = true := by decide +kernel
theorem scan142171 : batch 142171 = true := by decide +kernel
theorem scan232261 : batch 232261 = true := by decide +kernel
theorem scan292321 : batch 292321 = true := by decide +kernel
theorem scan322351 : batch 322351 = true := by decide +kernel
theorem scan352381 : batch 352381 = true := by decide +kernel
theorem scan442471 : batch 442471 = true := by decide +kernel
theorem scan472501 : batch 472501 = true := by decide +kernel
theorem scan502531 : batch 502531 = true := by decide +kernel
theorem scan24361 : batch 24361 = true := by decide +kernel
theorem scan114451 : batch 114451 = true := by decide +kernel
theorem scan174511 : batch 174511 = true := by decide +kernel
theorem scan204541 : batch 204541 = true := by decide +kernel
theorem scan234571 : batch 234571 = true := by decide +kernel
theorem scan324661 : batch 324661 = true := by decide +kernel
theorem scan354691 : batch 354691 = true := by decide +kernel
theorem scan384721 : batch 384721 = true := by decide +kernel
theorem scan444781 : batch 444781 = true := by decide +kernel
theorem scan89041 : batch 89041 = true := by decide +kernel
theorem scan119071 : batch 119071 = true := by decide +kernel
theorem scan149101 : batch 149101 = true := by decide +kernel
theorem scan209161 : batch 209161 = true := by decide +kernel
theorem scan299251 : batch 299251 = true := by decide +kernel
theorem scan389341 : batch 389341 = true := by decide +kernel
theorem scan449401 : batch 449401 = true := by decide +kernel
theorem scan479431 : batch 479431 = true := by decide +kernel
theorem scan509461 : batch 509461 = true := by decide +kernel
theorem scan8401 : batch 8401 = true := by decide +kernel
theorem scan38431 : batch 38431 = true := by decide +kernel
theorem scan98491 : batch 98491 = true := by decide +kernel
theorem scan188581 : batch 188581 = true := by decide +kernel
theorem scan278671 : batch 278671 = true := by decide +kernel
theorem scan338731 : batch 338731 = true := by decide +kernel
theorem scan368761 : batch 368761 = true := by decide +kernel
theorem scan398791 : batch 398791 = true := by decide +kernel
theorem scan488881 : batch 488881 = true := by decide +kernel
theorem scan70771 : batch 70771 = true := by decide +kernel
theorem scan160861 : batch 160861 = true := by decide +kernel
theorem scan220921 : batch 220921 = true := by decide +kernel
theorem scan250951 : batch 250951 = true := by decide +kernel
theorem scan280981 : batch 280981 = true := by decide +kernel
theorem scan371071 : batch 371071 = true := by decide +kernel
theorem scan401101 : batch 401101 = true := by decide +kernel
theorem scan431131 : batch 431131 = true := by decide +kernel
theorem scan491191 : batch 491191 = true := by decide +kernel
theorem scan15331 : batch 15331 = true := by decide +kernel
theorem scan45361 : batch 45361 = true := by decide +kernel
theorem scan135451 : batch 135451 = true := by decide +kernel
theorem scan165481 : batch 165481 = true := by decide +kernel
theorem scan195511 : batch 195511 = true := by decide +kernel
theorem scan255571 : batch 255571 = true := by decide +kernel
theorem scan345661 : batch 345661 = true := by decide +kernel
theorem scan435751 : batch 435751 = true := by decide +kernel
theorem scan495811 : batch 495811 = true := by decide +kernel
theorem scan17641 : batch 17641 = true := by decide +kernel
theorem scan47671 : batch 47671 = true := by decide +kernel
theorem scan77701 : batch 77701 = true := by decide +kernel
theorem scan137761 : batch 137761 = true := by decide +kernel
theorem scan227851 : batch 227851 = true := by decide +kernel
theorem scan317941 : batch 317941 = true := by decide +kernel
theorem scan378001 : batch 378001 = true := by decide +kernel
theorem scan408031 : batch 408031 = true := by decide +kernel
theorem scan438061 : batch 438061 = true := by decide +kernel
theorem scan19951 : batch 19951 = true := by decide +kernel
theorem scan110041 : batch 110041 = true := by decide +kernel
theorem scan200131 : batch 200131 = true := by decide +kernel
theorem scan260191 : batch 260191 = true := by decide +kernel
theorem scan290221 : batch 290221 = true := by decide +kernel
theorem scan320251 : batch 320251 = true := by decide +kernel
theorem scan410341 : batch 410341 = true := by decide +kernel
theorem scan440371 : batch 440371 = true := by decide +kernel
theorem scan470401 : batch 470401 = true := by decide +kernel
theorem scan24571 : batch 24571 = true := by decide +kernel
theorem scan54601 : batch 54601 = true := by decide +kernel
theorem scan84631 : batch 84631 = true := by decide +kernel
theorem scan174721 : batch 174721 = true := by decide +kernel
theorem scan204751 : batch 204751 = true := by decide +kernel
theorem scan234781 : batch 234781 = true := by decide +kernel
theorem scan294841 : batch 294841 = true := by decide +kernel
theorem scan384931 : batch 384931 = true := by decide +kernel
theorem scan475021 : batch 475021 = true := by decide +kernel
theorem scan56911 : batch 56911 = true := by decide +kernel
theorem scan86941 : batch 86941 = true := by decide +kernel
theorem scan116971 : batch 116971 = true := by decide +kernel
theorem scan177031 : batch 177031 = true := by decide +kernel
theorem scan267121 : batch 267121 = true := by decide +kernel
theorem scan357211 : batch 357211 = true := by decide +kernel
theorem scan417271 : batch 417271 = true := by decide +kernel
theorem scan447301 : batch 447301 = true := by decide +kernel
theorem scan477331 : batch 477331 = true := by decide +kernel
theorem scan71191 : batch 71191 = true := by decide +kernel
theorem scan101221 : batch 101221 = true := by decide +kernel
theorem scan131251 : batch 131251 = true := by decide +kernel
theorem scan191311 : batch 191311 = true := by decide +kernel
theorem scan281401 : batch 281401 = true := by decide +kernel
theorem scan371491 : batch 371491 = true := by decide +kernel
theorem scan431551 : batch 431551 = true := by decide +kernel
theorem scan461581 : batch 461581 = true := by decide +kernel
theorem scan491611 : batch 491611 = true := by decide +kernel
theorem scan13441 : batch 13441 = true := by decide +kernel
theorem scan73501 : batch 73501 = true := by decide +kernel
theorem scan163591 : batch 163591 = true := by decide +kernel
theorem scan253681 : batch 253681 = true := by decide +kernel
theorem scan313741 : batch 313741 = true := by decide +kernel
theorem scan343771 : batch 343771 = true := by decide +kernel
theorem scan373801 : batch 373801 = true := by decide +kernel
theorem scan463891 : batch 463891 = true := by decide +kernel
theorem scan493921 : batch 493921 = true := by decide +kernel
theorem scan18061 : batch 18061 = true := by decide +kernel
theorem scan78121 : batch 78121 = true := by decide +kernel
theorem scan108151 : batch 108151 = true := by decide +kernel
theorem scan138181 : batch 138181 = true := by decide +kernel
theorem scan228271 : batch 228271 = true := by decide +kernel
theorem scan258301 : batch 258301 = true := by decide +kernel
theorem scan288331 : batch 288331 = true := by decide +kernel
theorem scan348391 : batch 348391 = true := by decide +kernel
theorem scan438481 : batch 438481 = true := by decide +kernel
theorem scan20371 : batch 20371 = true := by decide +kernel
theorem scan110461 : batch 110461 = true := by decide +kernel
theorem scan140491 : batch 140491 = true := by decide +kernel
theorem scan170521 : batch 170521 = true := by decide +kernel
theorem scan230581 : batch 230581 = true := by decide +kernel
theorem scan320671 : batch 320671 = true := by decide +kernel
theorem scan410761 : batch 410761 = true := by decide +kernel
theorem scan470821 : batch 470821 = true := by decide +kernel
theorem scan500851 : batch 500851 = true := by decide +kernel
theorem scan22681 : batch 22681 = true := by decide +kernel
theorem scan52711 : batch 52711 = true := by decide +kernel
theorem scan112771 : batch 112771 = true := by decide +kernel
theorem scan202861 : batch 202861 = true := by decide +kernel
theorem scan292951 : batch 292951 = true := by decide +kernel
theorem scan353011 : batch 353011 = true := by decide +kernel
theorem scan383041 : batch 383041 = true := by decide +kernel
theorem scan413071 : batch 413071 = true := by decide +kernel
theorem scan503161 : batch 503161 = true := by decide +kernel
theorem scan57331 : batch 57331 = true := by decide +kernel
theorem scan117391 : batch 117391 = true := by decide +kernel
theorem scan147421 : batch 147421 = true := by decide +kernel
theorem scan177451 : batch 177451 = true := by decide +kernel
theorem scan267541 : batch 267541 = true := by decide +kernel
theorem scan297571 : batch 297571 = true := by decide +kernel
theorem scan327601 : batch 327601 = true := by decide +kernel
theorem scan387661 : batch 387661 = true := by decide +kernel
theorem scan477751 : batch 477751 = true := by decide +kernel
theorem scan29611 : batch 29611 = true := by decide +kernel
theorem scan59641 : batch 59641 = true := by decide +kernel
theorem scan149731 : batch 149731 = true := by decide +kernel
theorem scan179761 : batch 179761 = true := by decide +kernel
theorem scan209791 : batch 209791 = true := by decide +kernel
theorem scan269851 : batch 269851 = true := by decide +kernel
theorem scan359941 : batch 359941 = true := by decide +kernel
theorem scan450031 : batch 450031 = true := by decide +kernel
theorem scan510091 : batch 510091 = true := by decide +kernel
theorem scan64471 : batch 64471 = true := by decide +kernel
theorem scan124531 : batch 124531 = true := by decide +kernel
theorem scan154561 : batch 154561 = true := by decide +kernel
theorem scan184591 : batch 184591 = true := by decide +kernel
theorem scan274681 : batch 274681 = true := by decide +kernel
theorem scan304711 : batch 304711 = true := by decide +kernel
theorem scan334741 : batch 334741 = true := by decide +kernel
theorem scan394801 : batch 394801 = true := by decide +kernel
theorem scan484891 : batch 484891 = true := by decide +kernel
theorem scan6721 : batch 6721 = true := by decide +kernel
theorem scan36751 : batch 36751 = true := by decide +kernel
theorem scan66781 : batch 66781 = true := by decide +kernel
theorem scan156871 : batch 156871 = true := by decide +kernel
theorem scan186901 : batch 186901 = true := by decide +kernel
theorem scan216931 : batch 216931 = true := by decide +kernel
theorem scan276991 : batch 276991 = true := by decide +kernel
theorem scan367081 : batch 367081 = true := by decide +kernel
theorem scan457171 : batch 457171 = true := by decide +kernel
theorem scan39061 : batch 39061 = true := by decide +kernel
theorem scan69091 : batch 69091 = true := by decide +kernel
theorem scan99121 : batch 99121 = true := by decide +kernel
theorem scan159181 : batch 159181 = true := by decide +kernel
theorem scan249271 : batch 249271 = true := by decide +kernel
theorem scan339361 : batch 339361 = true := by decide +kernel
theorem scan399421 : batch 399421 = true := by decide +kernel
theorem scan429451 : batch 429451 = true := by decide +kernel
theorem scan459481 : batch 459481 = true := by decide +kernel
theorem scan13651 : batch 13651 = true := by decide +kernel
theorem scan103741 : batch 103741 = true := by decide +kernel
theorem scan163801 : batch 163801 = true := by decide +kernel
theorem scan193831 : batch 193831 = true := by decide +kernel
theorem scan223861 : batch 223861 = true := by decide +kernel
theorem scan313951 : batch 313951 = true := by decide +kernel
theorem scan343981 : batch 343981 = true := by decide +kernel
theorem scan374011 : batch 374011 = true := by decide +kernel
theorem scan434071 : batch 434071 = true := by decide +kernel
theorem scan45991 : batch 45991 = true := by decide +kernel
theorem scan76021 : batch 76021 = true := by decide +kernel
theorem scan106051 : batch 106051 = true := by decide +kernel
theorem scan196141 : batch 196141 = true := by decide +kernel
theorem scan226171 : batch 226171 = true := by decide +kernel
theorem scan256201 : batch 256201 = true := by decide +kernel
theorem scan316261 : batch 316261 = true := by decide +kernel
theorem scan406351 : batch 406351 = true := by decide +kernel
theorem scan496441 : batch 496441 = true := by decide +kernel
theorem scan27511 : batch 27511 = true := by decide +kernel
theorem scan117601 : batch 117601 = true := by decide +kernel
theorem scan147631 : batch 147631 = true := by decide +kernel
theorem scan177661 : batch 177661 = true := by decide +kernel
theorem scan237721 : batch 237721 = true := by decide +kernel
theorem scan327811 : batch 327811 = true := by decide +kernel
theorem scan417901 : batch 417901 = true := by decide +kernel
theorem scan477961 : batch 477961 = true := by decide +kernel
theorem scan507991 : batch 507991 = true := by decide +kernel
theorem scan29821 : batch 29821 = true := by decide +kernel
theorem scan59851 : batch 59851 = true := by decide +kernel
theorem scan119911 : batch 119911 = true := by decide +kernel
theorem scan210001 : batch 210001 = true := by decide +kernel
theorem scan300091 : batch 300091 = true := by decide +kernel
theorem scan360151 : batch 360151 = true := by decide +kernel
theorem scan390181 : batch 390181 = true := by decide +kernel
theorem scan420211 : batch 420211 = true := by decide +kernel
theorem scan510301 : batch 510301 = true := by decide +kernel

theorem checked : complete 1 = true := by
  unfold complete
  rw [expand]
  exact cons scan211 (cons scan60271 (cons scan90301 (cons scan120331 (
    cons scan210421 (cons scan240451 (cons scan270481 (cons scan330541 (
    cons scan420631 (cons scan2521 (cons scan92611 (cons scan122641 (
    cons scan152671 (cons scan212731 (cons scan302821 (cons scan392911 (
    cons scan452971 (cons scan483001 (cons scan67201 (cons scan157291 (
    cons scan217351 (cons scan247381 (cons scan277411 (cons scan367501 (
    cons scan397531 (cons scan427561 (cons scan487621 (cons scan39481 (
    cons scan99541 (cons scan129571 (cons scan159601 (cons scan249691 (
    cons scan279721 (cons scan309751 (cons scan369811 (cons scan459901 (
    cons scan11761 (cons scan41791 (cons scan131881 (cons scan161911 (
    cons scan191941 (cons scan252001 (cons scan342091 (cons scan432181 (
    cons scan492241 (cons scan16381 (cons scan106471 (cons scan196561 (
    cons scan256621 (cons scan286651 (cons scan316681 (cons scan406771 (
    cons scan436801 (cons scan466831 (cons scan78751 (cons scan138811 (
    cons scan168841 (cons scan198871 (cons scan288961 (cons scan318991 (
    cons scan349021 (cons scan409081 (cons scan499171 (cons scan5671 (
    cons scan95761 (cons scan185851 (cons scan245911 (cons scan275941 (
    cons scan305971 (cons scan396061 (cons scan426091 (cons scan456121 (
    cons scan68041 (cons scan128101 (cons scan158131 (cons scan188161 (
    cons scan278251 (cons scan308281 (cons scan338311 (cons scan398371 (
    cons scan488461 (cons scan42631 (cons scan72661 (cons scan102691 (
    cons scan162751 (cons scan252841 (cons scan342931 (cons scan402991 (
    cons scan433021 (cons scan463051 (cons scan44941 (cons scan135031 (
    cons scan225121 (cons scan285181 (cons scan315211 (cons scan345241 (
    cons scan435331 (cons scan465361 (cons scan495391 (cons scan17221 (
    cons scan107311 (cons scan167371 (cons scan197401 (cons scan227431 (
    cons scan317521 (cons scan347551 (cons scan377581 (cons scan437641 (
    cons scan81901 (cons scan111931 (cons scan141961 (cons scan202021 (
    cons scan292111 (cons scan382201 (cons scan442261 (cons scan472291 (
    cons scan502321 (cons scan24151 (cons scan84211 (cons scan174301 (
    cons scan264391 (cons scan324451 (cons scan354481 (cons scan384511 (
    cons scan474601 (cons scan504631 (cons scan1261 (cons scan31291 (
    cons scan91351 (cons scan181441 (cons scan271531 (cons scan331591 (
    cons scan361621 (cons scan391651 (cons scan481741 (cons scan63631 (
    cons scan153721 (cons scan213781 (cons scan243811 (cons scan273841 (
    cons scan363931 (cons scan393961 (cons scan423991 (cons scan484051 (
    cons scan8191 (cons scan38221 (cons scan128311 (cons scan158341 (
    cons scan188371 (cons scan248431 (cons scan338521 (cons scan428611 (
    cons scan488671 (cons scan10501 (cons scan40531 (cons scan70561 (
    cons scan130621 (cons scan220711 (cons scan310801 (cons scan370861 (
    cons scan400891 (cons scan430921 (cons scan52081 (cons scan142171 (
    cons scan232261 (cons scan292321 (cons scan322351 (cons scan352381 (
    cons scan442471 (cons scan472501 (cons scan502531 (cons scan24361 (
    cons scan114451 (cons scan174511 (cons scan204541 (cons scan234571 (
    cons scan324661 (cons scan354691 (cons scan384721 (cons scan444781 (
    cons scan89041 (cons scan119071 (cons scan149101 (cons scan209161 (
    cons scan299251 (cons scan389341 (cons scan449401 (cons scan479431 (
    cons scan509461 (cons scan8401 (cons scan38431 (cons scan98491 (
    cons scan188581 (cons scan278671 (cons scan338731 (cons scan368761 (
    cons scan398791 (cons scan488881 (cons scan70771 (cons scan160861 (
    cons scan220921 (cons scan250951 (cons scan280981 (cons scan371071 (
    cons scan401101 (cons scan431131 (cons scan491191 (cons scan15331 (
    cons scan45361 (cons scan135451 (cons scan165481 (cons scan195511 (
    cons scan255571 (cons scan345661 (cons scan435751 (cons scan495811 (
    cons scan17641 (cons scan47671 (cons scan77701 (cons scan137761 (
    cons scan227851 (cons scan317941 (cons scan378001 (cons scan408031 (
    cons scan438061 (cons scan19951 (cons scan110041 (cons scan200131 (
    cons scan260191 (cons scan290221 (cons scan320251 (cons scan410341 (
    cons scan440371 (cons scan470401 (cons scan24571 (cons scan54601 (
    cons scan84631 (cons scan174721 (cons scan204751 (cons scan234781 (
    cons scan294841 (cons scan384931 (cons scan475021 (cons scan56911 (
    cons scan86941 (cons scan116971 (cons scan177031 (cons scan267121 (
    cons scan357211 (cons scan417271 (cons scan447301 (cons scan477331 (
    cons scan71191 (cons scan101221 (cons scan131251 (cons scan191311 (
    cons scan281401 (cons scan371491 (cons scan431551 (cons scan461581 (
    cons scan491611 (cons scan13441 (cons scan73501 (cons scan163591 (
    cons scan253681 (cons scan313741 (cons scan343771 (cons scan373801 (
    cons scan463891 (cons scan493921 (cons scan18061 (cons scan78121 (
    cons scan108151 (cons scan138181 (cons scan228271 (cons scan258301 (
    cons scan288331 (cons scan348391 (cons scan438481 (cons scan20371 (
    cons scan110461 (cons scan140491 (cons scan170521 (cons scan230581 (
    cons scan320671 (cons scan410761 (cons scan470821 (cons scan500851 (
    cons scan22681 (cons scan52711 (cons scan112771 (cons scan202861 (
    cons scan292951 (cons scan353011 (cons scan383041 (cons scan413071 (
    cons scan503161 (cons scan57331 (cons scan117391 (cons scan147421 (
    cons scan177451 (cons scan267541 (cons scan297571 (cons scan327601 (
    cons scan387661 (cons scan477751 (cons scan29611 (cons scan59641 (
    cons scan149731 (cons scan179761 (cons scan209791 (cons scan269851 (
    cons scan359941 (cons scan450031 (cons scan510091 (cons scan64471 (
    cons scan124531 (cons scan154561 (cons scan184591 (cons scan274681 (
    cons scan304711 (cons scan334741 (cons scan394801 (cons scan484891 (
    cons scan6721 (cons scan36751 (cons scan66781 (cons scan156871 (
    cons scan186901 (cons scan216931 (cons scan276991 (cons scan367081 (
    cons scan457171 (cons scan39061 (cons scan69091 (cons scan99121 (
    cons scan159181 (cons scan249271 (cons scan339361 (cons scan399421 (
    cons scan429451 (cons scan459481 (cons scan13651 (cons scan103741 (
    cons scan163801 (cons scan193831 (cons scan223861 (cons scan313951 (
    cons scan343981 (cons scan374011 (cons scan434071 (cons scan45991 (
    cons scan76021 (cons scan106051 (cons scan196141 (cons scan226171 (
    cons scan256201 (cons scan316261 (cons scan406351 (cons scan496441 (
    cons scan27511 (cons scan117601 (cons scan147631 (cons scan177661 (
    cons scan237721 (cons scan327811 (cons scan417901 (cons scan477961 (
    cons scan507991 (cons scan29821 (cons scan59851 (cons scan119911 (
    cons scan210001 (cons scan300091 (cons scan360151 (cons scan390181 (
    cons scan420211 (cons scan510301 (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Oct.Shift.Sweep.B1
