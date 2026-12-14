import Bands

/-! Finite sieve for eligible integers congruent to 151 modulo 210. -/

namespace Oct.Shift.Sweep.B151

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem expand : run front 210 151 =
    [62521,92551,122581,182641,272731,362821,422881,452911,482941,4771,64831,154921,245011,305071,335101,365131,455221,485251,37111,127201,187261,217291,247321,337411,367441,397471,457531,11701,101791,131821,161851,221911,312001,402091,462151,492181,14011,44041,104101,194191,284281,344341,374371,404401,494491,25561,115651,205741,265801,295831,325861,415951,445981,476011,87931,147991,178021,208051,298141,328171,358201,418261,508351,571,90661,180751,240811,270841,300871,390961,420991,451021,5191,35221,65251,155341,185371,215401,275461,365551,455641,37531,67561,97591,157651,247741,337831,397891,427921,457951,39841,129931,220021,280081,310111,340141,430231,460261,490291,44461,74491,104521,194611,224641,254671,314731,404821,494911,76801,106831,136861,196921,287011,377101,437161,467191,497221,28291,58321,118381,208471,298561,358621,388651,418681,508771,30811,90871,120901,150931,241021,271051,301081,361141,451231,3091,33121,123211,153241,183271,243331,333421,423511,483571,44671,74701,104731,164791,254881,344971,405031,435061,465091,46981,137071,227161,287221,317251,347281,437371,467401,497431,51601,81631,111661,201751,231781,261811,321871,411961,502051,83941,113971,144001,204061,294151,384241,444301,474331,504361,26191,86251,176341,266431,326491,356521,386551,476641,506671,33541,123631,183691,213721,243751,333841,363871,393901,453961,5821,65881,95911,125941,216031,246061,276091,336151,426241,17371,47401,137491,167521,197551,257611,347701,437791,497851,19681,49711,79741,139801,229891,319981,380041,410071,440101,84361,144421,174451,204481,294571,324601,354631,414691,504781,26611,56641,86671,176761,206791,236821,296881,386971,477061,58951,88981,119011,179071,269161,359251,419311,449341,479371,62101,152191,212251,242281,272311,362401,392431,422461,482521,34381,94441,124471,154501,244591,274621,304651,364711,454801,8971,39001,69031,129091,219181,309271,369331,399361,429391,11281,101371,191461,251521,281551,311581,401671,431701,461731,22831,112921,172981,203011,233041,323131,353161,383191,443251,55171,85201,115231,205321,235351,265381,325441,415531,505621,29761,89821,179911,270001,330061,360091,390121,480211,510241,69241,159331,219391,249421,279451,369541,399571,429601,489661,41521,101581,131611,161641,251731,281761,311791,371851,461941,16111,46141,76171,136231,226321,316411,376471,406501,436531,18421,108511,198601,258661,288691,318721,408811,438841,468871,80791,140851,170881,200911,291001,321031,351061,411121,501211,55381,85411,115441,175501,265591,355681,415741,445771,475801,57691,147781,237871,297931,327961,357991,448081,478111,508141] := by decide +kernel

theorem scan62521 : batch 62521 = true := by decide +kernel
theorem scan92551 : batch 92551 = true := by decide +kernel
theorem scan122581 : batch 122581 = true := by decide +kernel
theorem scan182641 : batch 182641 = true := by decide +kernel
theorem scan272731 : batch 272731 = true := by decide +kernel
theorem scan362821 : batch 362821 = true := by decide +kernel
theorem scan422881 : batch 422881 = true := by decide +kernel
theorem scan452911 : batch 452911 = true := by decide +kernel
theorem scan482941 : batch 482941 = true := by decide +kernel
theorem scan4771 : batch 4771 = true := by decide +kernel
theorem scan64831 : batch 64831 = true := by decide +kernel
theorem scan154921 : batch 154921 = true := by decide +kernel
theorem scan245011 : batch 245011 = true := by decide +kernel
theorem scan305071 : batch 305071 = true := by decide +kernel
theorem scan335101 : batch 335101 = true := by decide +kernel
theorem scan365131 : batch 365131 = true := by decide +kernel
theorem scan455221 : batch 455221 = true := by decide +kernel
theorem scan485251 : batch 485251 = true := by decide +kernel
theorem scan37111 : batch 37111 = true := by decide +kernel
theorem scan127201 : batch 127201 = true := by decide +kernel
theorem scan187261 : batch 187261 = true := by decide +kernel
theorem scan217291 : batch 217291 = true := by decide +kernel
theorem scan247321 : batch 247321 = true := by decide +kernel
theorem scan337411 : batch 337411 = true := by decide +kernel
theorem scan367441 : batch 367441 = true := by decide +kernel
theorem scan397471 : batch 397471 = true := by decide +kernel
theorem scan457531 : batch 457531 = true := by decide +kernel
theorem scan11701 : batch 11701 = true := by decide +kernel
theorem scan101791 : batch 101791 = true := by decide +kernel
theorem scan131821 : batch 131821 = true := by decide +kernel
theorem scan161851 : batch 161851 = true := by decide +kernel
theorem scan221911 : batch 221911 = true := by decide +kernel
theorem scan312001 : batch 312001 = true := by decide +kernel
theorem scan402091 : batch 402091 = true := by decide +kernel
theorem scan462151 : batch 462151 = true := by decide +kernel
theorem scan492181 : batch 492181 = true := by decide +kernel
theorem scan14011 : batch 14011 = true := by decide +kernel
theorem scan44041 : batch 44041 = true := by decide +kernel
theorem scan104101 : batch 104101 = true := by decide +kernel
theorem scan194191 : batch 194191 = true := by decide +kernel
theorem scan284281 : batch 284281 = true := by decide +kernel
theorem scan344341 : batch 344341 = true := by decide +kernel
theorem scan374371 : batch 374371 = true := by decide +kernel
theorem scan404401 : batch 404401 = true := by decide +kernel
theorem scan494491 : batch 494491 = true := by decide +kernel
theorem scan25561 : batch 25561 = true := by decide +kernel
theorem scan115651 : batch 115651 = true := by decide +kernel
theorem scan205741 : batch 205741 = true := by decide +kernel
theorem scan265801 : batch 265801 = true := by decide +kernel
theorem scan295831 : batch 295831 = true := by decide +kernel
theorem scan325861 : batch 325861 = true := by decide +kernel
theorem scan415951 : batch 415951 = true := by decide +kernel
theorem scan445981 : batch 445981 = true := by decide +kernel
theorem scan476011 : batch 476011 = true := by decide +kernel
theorem scan87931 : batch 87931 = true := by decide +kernel
theorem scan147991 : batch 147991 = true := by decide +kernel
theorem scan178021 : batch 178021 = true := by decide +kernel
theorem scan208051 : batch 208051 = true := by decide +kernel
theorem scan298141 : batch 298141 = true := by decide +kernel
theorem scan328171 : batch 328171 = true := by decide +kernel
theorem scan358201 : batch 358201 = true := by decide +kernel
theorem scan418261 : batch 418261 = true := by decide +kernel
theorem scan508351 : batch 508351 = true := by decide +kernel
theorem scan571 : batch 571 = true := by decide +kernel
theorem scan90661 : batch 90661 = true := by decide +kernel
theorem scan180751 : batch 180751 = true := by decide +kernel
theorem scan240811 : batch 240811 = true := by decide +kernel
theorem scan270841 : batch 270841 = true := by decide +kernel
theorem scan300871 : batch 300871 = true := by decide +kernel
theorem scan390961 : batch 390961 = true := by decide +kernel
theorem scan420991 : batch 420991 = true := by decide +kernel
theorem scan451021 : batch 451021 = true := by decide +kernel
theorem scan5191 : batch 5191 = true := by decide +kernel
theorem scan35221 : batch 35221 = true := by decide +kernel
theorem scan65251 : batch 65251 = true := by decide +kernel
theorem scan155341 : batch 155341 = true := by decide +kernel
theorem scan185371 : batch 185371 = true := by decide +kernel
theorem scan215401 : batch 215401 = true := by decide +kernel
theorem scan275461 : batch 275461 = true := by decide +kernel
theorem scan365551 : batch 365551 = true := by decide +kernel
theorem scan455641 : batch 455641 = true := by decide +kernel
theorem scan37531 : batch 37531 = true := by decide +kernel
theorem scan67561 : batch 67561 = true := by decide +kernel
theorem scan97591 : batch 97591 = true := by decide +kernel
theorem scan157651 : batch 157651 = true := by decide +kernel
theorem scan247741 : batch 247741 = true := by decide +kernel
theorem scan337831 : batch 337831 = true := by decide +kernel
theorem scan397891 : batch 397891 = true := by decide +kernel
theorem scan427921 : batch 427921 = true := by decide +kernel
theorem scan457951 : batch 457951 = true := by decide +kernel
theorem scan39841 : batch 39841 = true := by decide +kernel
theorem scan129931 : batch 129931 = true := by decide +kernel
theorem scan220021 : batch 220021 = true := by decide +kernel
theorem scan280081 : batch 280081 = true := by decide +kernel
theorem scan310111 : batch 310111 = true := by decide +kernel
theorem scan340141 : batch 340141 = true := by decide +kernel
theorem scan430231 : batch 430231 = true := by decide +kernel
theorem scan460261 : batch 460261 = true := by decide +kernel
theorem scan490291 : batch 490291 = true := by decide +kernel
theorem scan44461 : batch 44461 = true := by decide +kernel
theorem scan74491 : batch 74491 = true := by decide +kernel
theorem scan104521 : batch 104521 = true := by decide +kernel
theorem scan194611 : batch 194611 = true := by decide +kernel
theorem scan224641 : batch 224641 = true := by decide +kernel
theorem scan254671 : batch 254671 = true := by decide +kernel
theorem scan314731 : batch 314731 = true := by decide +kernel
theorem scan404821 : batch 404821 = true := by decide +kernel
theorem scan494911 : batch 494911 = true := by decide +kernel
theorem scan76801 : batch 76801 = true := by decide +kernel
theorem scan106831 : batch 106831 = true := by decide +kernel
theorem scan136861 : batch 136861 = true := by decide +kernel
theorem scan196921 : batch 196921 = true := by decide +kernel
theorem scan287011 : batch 287011 = true := by decide +kernel
theorem scan377101 : batch 377101 = true := by decide +kernel
theorem scan437161 : batch 437161 = true := by decide +kernel
theorem scan467191 : batch 467191 = true := by decide +kernel
theorem scan497221 : batch 497221 = true := by decide +kernel
theorem scan28291 : batch 28291 = true := by decide +kernel
theorem scan58321 : batch 58321 = true := by decide +kernel
theorem scan118381 : batch 118381 = true := by decide +kernel
theorem scan208471 : batch 208471 = true := by decide +kernel
theorem scan298561 : batch 298561 = true := by decide +kernel
theorem scan358621 : batch 358621 = true := by decide +kernel
theorem scan388651 : batch 388651 = true := by decide +kernel
theorem scan418681 : batch 418681 = true := by decide +kernel
theorem scan508771 : batch 508771 = true := by decide +kernel
theorem scan30811 : batch 30811 = true := by decide +kernel
theorem scan90871 : batch 90871 = true := by decide +kernel
theorem scan120901 : batch 120901 = true := by decide +kernel
theorem scan150931 : batch 150931 = true := by decide +kernel
theorem scan241021 : batch 241021 = true := by decide +kernel
theorem scan271051 : batch 271051 = true := by decide +kernel
theorem scan301081 : batch 301081 = true := by decide +kernel
theorem scan361141 : batch 361141 = true := by decide +kernel
theorem scan451231 : batch 451231 = true := by decide +kernel
theorem scan3091 : batch 3091 = true := by decide +kernel
theorem scan33121 : batch 33121 = true := by decide +kernel
theorem scan123211 : batch 123211 = true := by decide +kernel
theorem scan153241 : batch 153241 = true := by decide +kernel
theorem scan183271 : batch 183271 = true := by decide +kernel
theorem scan243331 : batch 243331 = true := by decide +kernel
theorem scan333421 : batch 333421 = true := by decide +kernel
theorem scan423511 : batch 423511 = true := by decide +kernel
theorem scan483571 : batch 483571 = true := by decide +kernel
theorem scan44671 : batch 44671 = true := by decide +kernel
theorem scan74701 : batch 74701 = true := by decide +kernel
theorem scan104731 : batch 104731 = true := by decide +kernel
theorem scan164791 : batch 164791 = true := by decide +kernel
theorem scan254881 : batch 254881 = true := by decide +kernel
theorem scan344971 : batch 344971 = true := by decide +kernel
theorem scan405031 : batch 405031 = true := by decide +kernel
theorem scan435061 : batch 435061 = true := by decide +kernel
theorem scan465091 : batch 465091 = true := by decide +kernel
theorem scan46981 : batch 46981 = true := by decide +kernel
theorem scan137071 : batch 137071 = true := by decide +kernel
theorem scan227161 : batch 227161 = true := by decide +kernel
theorem scan287221 : batch 287221 = true := by decide +kernel
theorem scan317251 : batch 317251 = true := by decide +kernel
theorem scan347281 : batch 347281 = true := by decide +kernel
theorem scan437371 : batch 437371 = true := by decide +kernel
theorem scan467401 : batch 467401 = true := by decide +kernel
theorem scan497431 : batch 497431 = true := by decide +kernel
theorem scan51601 : batch 51601 = true := by decide +kernel
theorem scan81631 : batch 81631 = true := by decide +kernel
theorem scan111661 : batch 111661 = true := by decide +kernel
theorem scan201751 : batch 201751 = true := by decide +kernel
theorem scan231781 : batch 231781 = true := by decide +kernel
theorem scan261811 : batch 261811 = true := by decide +kernel
theorem scan321871 : batch 321871 = true := by decide +kernel
theorem scan411961 : batch 411961 = true := by decide +kernel
theorem scan502051 : batch 502051 = true := by decide +kernel
theorem scan83941 : batch 83941 = true := by decide +kernel
theorem scan113971 : batch 113971 = true := by decide +kernel
theorem scan144001 : batch 144001 = true := by decide +kernel
theorem scan204061 : batch 204061 = true := by decide +kernel
theorem scan294151 : batch 294151 = true := by decide +kernel
theorem scan384241 : batch 384241 = true := by decide +kernel
theorem scan444301 : batch 444301 = true := by decide +kernel
theorem scan474331 : batch 474331 = true := by decide +kernel
theorem scan504361 : batch 504361 = true := by decide +kernel
theorem scan26191 : batch 26191 = true := by decide +kernel
theorem scan86251 : batch 86251 = true := by decide +kernel
theorem scan176341 : batch 176341 = true := by decide +kernel
theorem scan266431 : batch 266431 = true := by decide +kernel
theorem scan326491 : batch 326491 = true := by decide +kernel
theorem scan356521 : batch 356521 = true := by decide +kernel
theorem scan386551 : batch 386551 = true := by decide +kernel
theorem scan476641 : batch 476641 = true := by decide +kernel
theorem scan506671 : batch 506671 = true := by decide +kernel
theorem scan33541 : batch 33541 = true := by decide +kernel
theorem scan123631 : batch 123631 = true := by decide +kernel
theorem scan183691 : batch 183691 = true := by decide +kernel
theorem scan213721 : batch 213721 = true := by decide +kernel
theorem scan243751 : batch 243751 = true := by decide +kernel
theorem scan333841 : batch 333841 = true := by decide +kernel
theorem scan363871 : batch 363871 = true := by decide +kernel
theorem scan393901 : batch 393901 = true := by decide +kernel
theorem scan453961 : batch 453961 = true := by decide +kernel
theorem scan5821 : batch 5821 = true := by decide +kernel
theorem scan65881 : batch 65881 = true := by decide +kernel
theorem scan95911 : batch 95911 = true := by decide +kernel
theorem scan125941 : batch 125941 = true := by decide +kernel
theorem scan216031 : batch 216031 = true := by decide +kernel
theorem scan246061 : batch 246061 = true := by decide +kernel
theorem scan276091 : batch 276091 = true := by decide +kernel
theorem scan336151 : batch 336151 = true := by decide +kernel
theorem scan426241 : batch 426241 = true := by decide +kernel
theorem scan17371 : batch 17371 = true := by decide +kernel
theorem scan47401 : batch 47401 = true := by decide +kernel
theorem scan137491 : batch 137491 = true := by decide +kernel
theorem scan167521 : batch 167521 = true := by decide +kernel
theorem scan197551 : batch 197551 = true := by decide +kernel
theorem scan257611 : batch 257611 = true := by decide +kernel
theorem scan347701 : batch 347701 = true := by decide +kernel
theorem scan437791 : batch 437791 = true := by decide +kernel
theorem scan497851 : batch 497851 = true := by decide +kernel
theorem scan19681 : batch 19681 = true := by decide +kernel
theorem scan49711 : batch 49711 = true := by decide +kernel
theorem scan79741 : batch 79741 = true := by decide +kernel
theorem scan139801 : batch 139801 = true := by decide +kernel
theorem scan229891 : batch 229891 = true := by decide +kernel
theorem scan319981 : batch 319981 = true := by decide +kernel
theorem scan380041 : batch 380041 = true := by decide +kernel
theorem scan410071 : batch 410071 = true := by decide +kernel
theorem scan440101 : batch 440101 = true := by decide +kernel
theorem scan84361 : batch 84361 = true := by decide +kernel
theorem scan144421 : batch 144421 = true := by decide +kernel
theorem scan174451 : batch 174451 = true := by decide +kernel
theorem scan204481 : batch 204481 = true := by decide +kernel
theorem scan294571 : batch 294571 = true := by decide +kernel
theorem scan324601 : batch 324601 = true := by decide +kernel
theorem scan354631 : batch 354631 = true := by decide +kernel
theorem scan414691 : batch 414691 = true := by decide +kernel
theorem scan504781 : batch 504781 = true := by decide +kernel
theorem scan26611 : batch 26611 = true := by decide +kernel
theorem scan56641 : batch 56641 = true := by decide +kernel
theorem scan86671 : batch 86671 = true := by decide +kernel
theorem scan176761 : batch 176761 = true := by decide +kernel
theorem scan206791 : batch 206791 = true := by decide +kernel
theorem scan236821 : batch 236821 = true := by decide +kernel
theorem scan296881 : batch 296881 = true := by decide +kernel
theorem scan386971 : batch 386971 = true := by decide +kernel
theorem scan477061 : batch 477061 = true := by decide +kernel
theorem scan58951 : batch 58951 = true := by decide +kernel
theorem scan88981 : batch 88981 = true := by decide +kernel
theorem scan119011 : batch 119011 = true := by decide +kernel
theorem scan179071 : batch 179071 = true := by decide +kernel
theorem scan269161 : batch 269161 = true := by decide +kernel
theorem scan359251 : batch 359251 = true := by decide +kernel
theorem scan419311 : batch 419311 = true := by decide +kernel
theorem scan449341 : batch 449341 = true := by decide +kernel
theorem scan479371 : batch 479371 = true := by decide +kernel
theorem scan62101 : batch 62101 = true := by decide +kernel
theorem scan152191 : batch 152191 = true := by decide +kernel
theorem scan212251 : batch 212251 = true := by decide +kernel
theorem scan242281 : batch 242281 = true := by decide +kernel
theorem scan272311 : batch 272311 = true := by decide +kernel
theorem scan362401 : batch 362401 = true := by decide +kernel
theorem scan392431 : batch 392431 = true := by decide +kernel
theorem scan422461 : batch 422461 = true := by decide +kernel
theorem scan482521 : batch 482521 = true := by decide +kernel
theorem scan34381 : batch 34381 = true := by decide +kernel
theorem scan94441 : batch 94441 = true := by decide +kernel
theorem scan124471 : batch 124471 = true := by decide +kernel
theorem scan154501 : batch 154501 = true := by decide +kernel
theorem scan244591 : batch 244591 = true := by decide +kernel
theorem scan274621 : batch 274621 = true := by decide +kernel
theorem scan304651 : batch 304651 = true := by decide +kernel
theorem scan364711 : batch 364711 = true := by decide +kernel
theorem scan454801 : batch 454801 = true := by decide +kernel
theorem scan8971 : batch 8971 = true := by decide +kernel
theorem scan39001 : batch 39001 = true := by decide +kernel
theorem scan69031 : batch 69031 = true := by decide +kernel
theorem scan129091 : batch 129091 = true := by decide +kernel
theorem scan219181 : batch 219181 = true := by decide +kernel
theorem scan309271 : batch 309271 = true := by decide +kernel
theorem scan369331 : batch 369331 = true := by decide +kernel
theorem scan399361 : batch 399361 = true := by decide +kernel
theorem scan429391 : batch 429391 = true := by decide +kernel
theorem scan11281 : batch 11281 = true := by decide +kernel
theorem scan101371 : batch 101371 = true := by decide +kernel
theorem scan191461 : batch 191461 = true := by decide +kernel
theorem scan251521 : batch 251521 = true := by decide +kernel
theorem scan281551 : batch 281551 = true := by decide +kernel
theorem scan311581 : batch 311581 = true := by decide +kernel
theorem scan401671 : batch 401671 = true := by decide +kernel
theorem scan431701 : batch 431701 = true := by decide +kernel
theorem scan461731 : batch 461731 = true := by decide +kernel
theorem scan22831 : batch 22831 = true := by decide +kernel
theorem scan112921 : batch 112921 = true := by decide +kernel
theorem scan172981 : batch 172981 = true := by decide +kernel
theorem scan203011 : batch 203011 = true := by decide +kernel
theorem scan233041 : batch 233041 = true := by decide +kernel
theorem scan323131 : batch 323131 = true := by decide +kernel
theorem scan353161 : batch 353161 = true := by decide +kernel
theorem scan383191 : batch 383191 = true := by decide +kernel
theorem scan443251 : batch 443251 = true := by decide +kernel
theorem scan55171 : batch 55171 = true := by decide +kernel
theorem scan85201 : batch 85201 = true := by decide +kernel
theorem scan115231 : batch 115231 = true := by decide +kernel
theorem scan205321 : batch 205321 = true := by decide +kernel
theorem scan235351 : batch 235351 = true := by decide +kernel
theorem scan265381 : batch 265381 = true := by decide +kernel
theorem scan325441 : batch 325441 = true := by decide +kernel
theorem scan415531 : batch 415531 = true := by decide +kernel
theorem scan505621 : batch 505621 = true := by decide +kernel
theorem scan29761 : batch 29761 = true := by decide +kernel
theorem scan89821 : batch 89821 = true := by decide +kernel
theorem scan179911 : batch 179911 = true := by decide +kernel
theorem scan270001 : batch 270001 = true := by decide +kernel
theorem scan330061 : batch 330061 = true := by decide +kernel
theorem scan360091 : batch 360091 = true := by decide +kernel
theorem scan390121 : batch 390121 = true := by decide +kernel
theorem scan480211 : batch 480211 = true := by decide +kernel
theorem scan510241 : batch 510241 = true := by decide +kernel
theorem scan69241 : batch 69241 = true := by decide +kernel
theorem scan159331 : batch 159331 = true := by decide +kernel
theorem scan219391 : batch 219391 = true := by decide +kernel
theorem scan249421 : batch 249421 = true := by decide +kernel
theorem scan279451 : batch 279451 = true := by decide +kernel
theorem scan369541 : batch 369541 = true := by decide +kernel
theorem scan399571 : batch 399571 = true := by decide +kernel
theorem scan429601 : batch 429601 = true := by decide +kernel
theorem scan489661 : batch 489661 = true := by decide +kernel
theorem scan41521 : batch 41521 = true := by decide +kernel
theorem scan101581 : batch 101581 = true := by decide +kernel
theorem scan131611 : batch 131611 = true := by decide +kernel
theorem scan161641 : batch 161641 = true := by decide +kernel
theorem scan251731 : batch 251731 = true := by decide +kernel
theorem scan281761 : batch 281761 = true := by decide +kernel
theorem scan311791 : batch 311791 = true := by decide +kernel
theorem scan371851 : batch 371851 = true := by decide +kernel
theorem scan461941 : batch 461941 = true := by decide +kernel
theorem scan16111 : batch 16111 = true := by decide +kernel
theorem scan46141 : batch 46141 = true := by decide +kernel
theorem scan76171 : batch 76171 = true := by decide +kernel
theorem scan136231 : batch 136231 = true := by decide +kernel
theorem scan226321 : batch 226321 = true := by decide +kernel
theorem scan316411 : batch 316411 = true := by decide +kernel
theorem scan376471 : batch 376471 = true := by decide +kernel
theorem scan406501 : batch 406501 = true := by decide +kernel
theorem scan436531 : batch 436531 = true := by decide +kernel
theorem scan18421 : batch 18421 = true := by decide +kernel
theorem scan108511 : batch 108511 = true := by decide +kernel
theorem scan198601 : batch 198601 = true := by decide +kernel
theorem scan258661 : batch 258661 = true := by decide +kernel
theorem scan288691 : batch 288691 = true := by decide +kernel
theorem scan318721 : batch 318721 = true := by decide +kernel
theorem scan408811 : batch 408811 = true := by decide +kernel
theorem scan438841 : batch 438841 = true := by decide +kernel
theorem scan468871 : batch 468871 = true := by decide +kernel
theorem scan80791 : batch 80791 = true := by decide +kernel
theorem scan140851 : batch 140851 = true := by decide +kernel
theorem scan170881 : batch 170881 = true := by decide +kernel
theorem scan200911 : batch 200911 = true := by decide +kernel
theorem scan291001 : batch 291001 = true := by decide +kernel
theorem scan321031 : batch 321031 = true := by decide +kernel
theorem scan351061 : batch 351061 = true := by decide +kernel
theorem scan411121 : batch 411121 = true := by decide +kernel
theorem scan501211 : batch 501211 = true := by decide +kernel
theorem scan55381 : batch 55381 = true := by decide +kernel
theorem scan85411 : batch 85411 = true := by decide +kernel
theorem scan115441 : batch 115441 = true := by decide +kernel
theorem scan175501 : batch 175501 = true := by decide +kernel
theorem scan265591 : batch 265591 = true := by decide +kernel
theorem scan355681 : batch 355681 = true := by decide +kernel
theorem scan415741 : batch 415741 = true := by decide +kernel
theorem scan445771 : batch 445771 = true := by decide +kernel
theorem scan475801 : batch 475801 = true := by decide +kernel
theorem scan57691 : batch 57691 = true := by decide +kernel
theorem scan147781 : batch 147781 = true := by decide +kernel
theorem scan237871 : batch 237871 = true := by decide +kernel
theorem scan297931 : batch 297931 = true := by decide +kernel
theorem scan327961 : batch 327961 = true := by decide +kernel
theorem scan357991 : batch 357991 = true := by decide +kernel
theorem scan448081 : batch 448081 = true := by decide +kernel
theorem scan478111 : batch 478111 = true := by decide +kernel
theorem scan508141 : batch 508141 = true := by decide +kernel

theorem checked : complete 151 = true := by
  unfold complete
  rw [expand]
  exact cons scan62521 (cons scan92551 (cons scan122581 (cons scan182641 (
    cons scan272731 (cons scan362821 (cons scan422881 (cons scan452911 (
    cons scan482941 (cons scan4771 (cons scan64831 (cons scan154921 (
    cons scan245011 (cons scan305071 (cons scan335101 (cons scan365131 (
    cons scan455221 (cons scan485251 (cons scan37111 (cons scan127201 (
    cons scan187261 (cons scan217291 (cons scan247321 (cons scan337411 (
    cons scan367441 (cons scan397471 (cons scan457531 (cons scan11701 (
    cons scan101791 (cons scan131821 (cons scan161851 (cons scan221911 (
    cons scan312001 (cons scan402091 (cons scan462151 (cons scan492181 (
    cons scan14011 (cons scan44041 (cons scan104101 (cons scan194191 (
    cons scan284281 (cons scan344341 (cons scan374371 (cons scan404401 (
    cons scan494491 (cons scan25561 (cons scan115651 (cons scan205741 (
    cons scan265801 (cons scan295831 (cons scan325861 (cons scan415951 (
    cons scan445981 (cons scan476011 (cons scan87931 (cons scan147991 (
    cons scan178021 (cons scan208051 (cons scan298141 (cons scan328171 (
    cons scan358201 (cons scan418261 (cons scan508351 (cons scan571 (
    cons scan90661 (cons scan180751 (cons scan240811 (cons scan270841 (
    cons scan300871 (cons scan390961 (cons scan420991 (cons scan451021 (
    cons scan5191 (cons scan35221 (cons scan65251 (cons scan155341 (
    cons scan185371 (cons scan215401 (cons scan275461 (cons scan365551 (
    cons scan455641 (cons scan37531 (cons scan67561 (cons scan97591 (
    cons scan157651 (cons scan247741 (cons scan337831 (cons scan397891 (
    cons scan427921 (cons scan457951 (cons scan39841 (cons scan129931 (
    cons scan220021 (cons scan280081 (cons scan310111 (cons scan340141 (
    cons scan430231 (cons scan460261 (cons scan490291 (cons scan44461 (
    cons scan74491 (cons scan104521 (cons scan194611 (cons scan224641 (
    cons scan254671 (cons scan314731 (cons scan404821 (cons scan494911 (
    cons scan76801 (cons scan106831 (cons scan136861 (cons scan196921 (
    cons scan287011 (cons scan377101 (cons scan437161 (cons scan467191 (
    cons scan497221 (cons scan28291 (cons scan58321 (cons scan118381 (
    cons scan208471 (cons scan298561 (cons scan358621 (cons scan388651 (
    cons scan418681 (cons scan508771 (cons scan30811 (cons scan90871 (
    cons scan120901 (cons scan150931 (cons scan241021 (cons scan271051 (
    cons scan301081 (cons scan361141 (cons scan451231 (cons scan3091 (
    cons scan33121 (cons scan123211 (cons scan153241 (cons scan183271 (
    cons scan243331 (cons scan333421 (cons scan423511 (cons scan483571 (
    cons scan44671 (cons scan74701 (cons scan104731 (cons scan164791 (
    cons scan254881 (cons scan344971 (cons scan405031 (cons scan435061 (
    cons scan465091 (cons scan46981 (cons scan137071 (cons scan227161 (
    cons scan287221 (cons scan317251 (cons scan347281 (cons scan437371 (
    cons scan467401 (cons scan497431 (cons scan51601 (cons scan81631 (
    cons scan111661 (cons scan201751 (cons scan231781 (cons scan261811 (
    cons scan321871 (cons scan411961 (cons scan502051 (cons scan83941 (
    cons scan113971 (cons scan144001 (cons scan204061 (cons scan294151 (
    cons scan384241 (cons scan444301 (cons scan474331 (cons scan504361 (
    cons scan26191 (cons scan86251 (cons scan176341 (cons scan266431 (
    cons scan326491 (cons scan356521 (cons scan386551 (cons scan476641 (
    cons scan506671 (cons scan33541 (cons scan123631 (cons scan183691 (
    cons scan213721 (cons scan243751 (cons scan333841 (cons scan363871 (
    cons scan393901 (cons scan453961 (cons scan5821 (cons scan65881 (
    cons scan95911 (cons scan125941 (cons scan216031 (cons scan246061 (
    cons scan276091 (cons scan336151 (cons scan426241 (cons scan17371 (
    cons scan47401 (cons scan137491 (cons scan167521 (cons scan197551 (
    cons scan257611 (cons scan347701 (cons scan437791 (cons scan497851 (
    cons scan19681 (cons scan49711 (cons scan79741 (cons scan139801 (
    cons scan229891 (cons scan319981 (cons scan380041 (cons scan410071 (
    cons scan440101 (cons scan84361 (cons scan144421 (cons scan174451 (
    cons scan204481 (cons scan294571 (cons scan324601 (cons scan354631 (
    cons scan414691 (cons scan504781 (cons scan26611 (cons scan56641 (
    cons scan86671 (cons scan176761 (cons scan206791 (cons scan236821 (
    cons scan296881 (cons scan386971 (cons scan477061 (cons scan58951 (
    cons scan88981 (cons scan119011 (cons scan179071 (cons scan269161 (
    cons scan359251 (cons scan419311 (cons scan449341 (cons scan479371 (
    cons scan62101 (cons scan152191 (cons scan212251 (cons scan242281 (
    cons scan272311 (cons scan362401 (cons scan392431 (cons scan422461 (
    cons scan482521 (cons scan34381 (cons scan94441 (cons scan124471 (
    cons scan154501 (cons scan244591 (cons scan274621 (cons scan304651 (
    cons scan364711 (cons scan454801 (cons scan8971 (cons scan39001 (
    cons scan69031 (cons scan129091 (cons scan219181 (cons scan309271 (
    cons scan369331 (cons scan399361 (cons scan429391 (cons scan11281 (
    cons scan101371 (cons scan191461 (cons scan251521 (cons scan281551 (
    cons scan311581 (cons scan401671 (cons scan431701 (cons scan461731 (
    cons scan22831 (cons scan112921 (cons scan172981 (cons scan203011 (
    cons scan233041 (cons scan323131 (cons scan353161 (cons scan383191 (
    cons scan443251 (cons scan55171 (cons scan85201 (cons scan115231 (
    cons scan205321 (cons scan235351 (cons scan265381 (cons scan325441 (
    cons scan415531 (cons scan505621 (cons scan29761 (cons scan89821 (
    cons scan179911 (cons scan270001 (cons scan330061 (cons scan360091 (
    cons scan390121 (cons scan480211 (cons scan510241 (cons scan69241 (
    cons scan159331 (cons scan219391 (cons scan249421 (cons scan279451 (
    cons scan369541 (cons scan399571 (cons scan429601 (cons scan489661 (
    cons scan41521 (cons scan101581 (cons scan131611 (cons scan161641 (
    cons scan251731 (cons scan281761 (cons scan311791 (cons scan371851 (
    cons scan461941 (cons scan16111 (cons scan46141 (cons scan76171 (
    cons scan136231 (cons scan226321 (cons scan316411 (cons scan376471 (
    cons scan406501 (cons scan436531 (cons scan18421 (cons scan108511 (
    cons scan198601 (cons scan258661 (cons scan288691 (cons scan318721 (
    cons scan408811 (cons scan438841 (cons scan468871 (cons scan80791 (
    cons scan140851 (cons scan170881 (cons scan200911 (cons scan291001 (
    cons scan321031 (cons scan351061 (cons scan411121 (cons scan501211 (
    cons scan55381 (cons scan85411 (cons scan115441 (cons scan175501 (
    cons scan265591 (cons scan355681 (cons scan415741 (cons scan445771 (
    cons scan475801 (cons scan57691 (cons scan147781 (cons scan237871 (
    cons scan297931 (cons scan327961 (cons scan357991 (cons scan448081 (
    cons scan478111 (cons scan508141 (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Oct.Shift.Sweep.B151
