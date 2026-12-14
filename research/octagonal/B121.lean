import Bands

/-! Finite sieve for eligible integers congruent to 121 modulo 210. -/

namespace Oct.Shift.Sweep.B121

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem expand : run front 210 121 =
    [30151,120241,210331,270391,300421,330451,420541,450571,480601,2431,92521,152581,182611,212641,302731,332761,362791,422851,34771,64801,94831,184921,214951,244981,305041,395131,485221,9361,69421,159511,249601,309661,339691,369721,459811,489841,41701,131791,191851,221881,251911,342001,372031,402061,462121,53251,113311,143341,173371,263461,293491,323521,383581,473671,25531,55561,145651,175681,205711,265771,355861,445951,506011,2851,32881,62911,122971,213061,303151,363211,393241,423271,5161,95251,185341,245401,275431,305461,395551,425581,455611,67531,127591,157621,187651,277741,307771,337801,397861,487951,42121,72151,102181,162241,252331,342421,402481,432511,462541,44431,134521,224611,284671,314701,344731,434821,464851,494881,55981,146071,206131,236161,266191,356281,386311,416341,476401,28261,88321,118351,148381,238471,268501,298531,358591,448681,31411,61441,91471,151531,241621,331711,391771,421801,451831,33721,123811,213901,273961,303991,334021,424111,454141,484171,38341,68371,98401,188491,218521,248551,308611,398701,488791,70681,100711,130741,190801,280891,370981,431041,461071,491101,12931,72991,163081,253171,313231,343261,373291,463381,493411,17551,77611,107641,137671,227761,257791,287821,347881,437971,19861,109951,139981,170011,230071,320161,410251,470311,500341,63961,124021,154051,184081,274171,304201,334231,394291,484381,6211,36241,66271,156361,186391,216421,276481,366571,456661,77821,107851,137881,197941,288031,378121,438181,468211,498241,20071,80131,170221,260311,320371,350401,380431,470521,500551,24691,84751,114781,144811,234901,264931,294961,355021,445111,27001,117091,147121,177151,237211,327301,417391,477451,507481,29311,59341,119401,209491,299581,359641,389671,419701,509791,4111,34141,124231,154261,184291,244351,334441,424531,484591,6421,36451,66481,126541,216631,306721,366781,396811,426841,71101,131161,161191,191221,281311,311341,341371,401431,491521,13351,43381,73411,163501,193531,223561,283621,373711,463801,45691,75721,105751,165811,255901,345991,406051,436081,466111,20281,110371,170431,200461,230491,320581,350611,380641,440701,52621,82651,112681,202771,232801,262831,322891,412981,503071,6841,66901,96931,126961,217051,247081,277111,337171,427261,9151,99241,129271,159301,219361,309451,399541,459601,489631,73831,163921,223981,254011,284041,374131,404161,434191,494251,46111,106171,136201,166231,256321,286351,316381,376441,466531,18391,48421,138511,168541,198571,258631,348721,438811,498871,23011,113101,203191,263251,293281,323311,413401,443431,473461,85381,145441,175471,205501,295591,325621,355651,415711,505801] := by decide +kernel

theorem scan30151 : batch 30151 = true := by decide +kernel
theorem scan120241 : batch 120241 = true := by decide +kernel
theorem scan210331 : batch 210331 = true := by decide +kernel
theorem scan270391 : batch 270391 = true := by decide +kernel
theorem scan300421 : batch 300421 = true := by decide +kernel
theorem scan330451 : batch 330451 = true := by decide +kernel
theorem scan420541 : batch 420541 = true := by decide +kernel
theorem scan450571 : batch 450571 = true := by decide +kernel
theorem scan480601 : batch 480601 = true := by decide +kernel
theorem scan2431 : batch 2431 = true := by decide +kernel
theorem scan92521 : batch 92521 = true := by decide +kernel
theorem scan152581 : batch 152581 = true := by decide +kernel
theorem scan182611 : batch 182611 = true := by decide +kernel
theorem scan212641 : batch 212641 = true := by decide +kernel
theorem scan302731 : batch 302731 = true := by decide +kernel
theorem scan332761 : batch 332761 = true := by decide +kernel
theorem scan362791 : batch 362791 = true := by decide +kernel
theorem scan422851 : batch 422851 = true := by decide +kernel
theorem scan34771 : batch 34771 = true := by decide +kernel
theorem scan64801 : batch 64801 = true := by decide +kernel
theorem scan94831 : batch 94831 = true := by decide +kernel
theorem scan184921 : batch 184921 = true := by decide +kernel
theorem scan214951 : batch 214951 = true := by decide +kernel
theorem scan244981 : batch 244981 = true := by decide +kernel
theorem scan305041 : batch 305041 = true := by decide +kernel
theorem scan395131 : batch 395131 = true := by decide +kernel
theorem scan485221 : batch 485221 = true := by decide +kernel
theorem scan9361 : batch 9361 = true := by decide +kernel
theorem scan69421 : batch 69421 = true := by decide +kernel
theorem scan159511 : batch 159511 = true := by decide +kernel
theorem scan249601 : batch 249601 = true := by decide +kernel
theorem scan309661 : batch 309661 = true := by decide +kernel
theorem scan339691 : batch 339691 = true := by decide +kernel
theorem scan369721 : batch 369721 = true := by decide +kernel
theorem scan459811 : batch 459811 = true := by decide +kernel
theorem scan489841 : batch 489841 = true := by decide +kernel
theorem scan41701 : batch 41701 = true := by decide +kernel
theorem scan131791 : batch 131791 = true := by decide +kernel
theorem scan191851 : batch 191851 = true := by decide +kernel
theorem scan221881 : batch 221881 = true := by decide +kernel
theorem scan251911 : batch 251911 = true := by decide +kernel
theorem scan342001 : batch 342001 = true := by decide +kernel
theorem scan372031 : batch 372031 = true := by decide +kernel
theorem scan402061 : batch 402061 = true := by decide +kernel
theorem scan462121 : batch 462121 = true := by decide +kernel
theorem scan53251 : batch 53251 = true := by decide +kernel
theorem scan113311 : batch 113311 = true := by decide +kernel
theorem scan143341 : batch 143341 = true := by decide +kernel
theorem scan173371 : batch 173371 = true := by decide +kernel
theorem scan263461 : batch 263461 = true := by decide +kernel
theorem scan293491 : batch 293491 = true := by decide +kernel
theorem scan323521 : batch 323521 = true := by decide +kernel
theorem scan383581 : batch 383581 = true := by decide +kernel
theorem scan473671 : batch 473671 = true := by decide +kernel
theorem scan25531 : batch 25531 = true := by decide +kernel
theorem scan55561 : batch 55561 = true := by decide +kernel
theorem scan145651 : batch 145651 = true := by decide +kernel
theorem scan175681 : batch 175681 = true := by decide +kernel
theorem scan205711 : batch 205711 = true := by decide +kernel
theorem scan265771 : batch 265771 = true := by decide +kernel
theorem scan355861 : batch 355861 = true := by decide +kernel
theorem scan445951 : batch 445951 = true := by decide +kernel
theorem scan506011 : batch 506011 = true := by decide +kernel
theorem scan2851 : batch 2851 = true := by decide +kernel
theorem scan32881 : batch 32881 = true := by decide +kernel
theorem scan62911 : batch 62911 = true := by decide +kernel
theorem scan122971 : batch 122971 = true := by decide +kernel
theorem scan213061 : batch 213061 = true := by decide +kernel
theorem scan303151 : batch 303151 = true := by decide +kernel
theorem scan363211 : batch 363211 = true := by decide +kernel
theorem scan393241 : batch 393241 = true := by decide +kernel
theorem scan423271 : batch 423271 = true := by decide +kernel
theorem scan5161 : batch 5161 = true := by decide +kernel
theorem scan95251 : batch 95251 = true := by decide +kernel
theorem scan185341 : batch 185341 = true := by decide +kernel
theorem scan245401 : batch 245401 = true := by decide +kernel
theorem scan275431 : batch 275431 = true := by decide +kernel
theorem scan305461 : batch 305461 = true := by decide +kernel
theorem scan395551 : batch 395551 = true := by decide +kernel
theorem scan425581 : batch 425581 = true := by decide +kernel
theorem scan455611 : batch 455611 = true := by decide +kernel
theorem scan67531 : batch 67531 = true := by decide +kernel
theorem scan127591 : batch 127591 = true := by decide +kernel
theorem scan157621 : batch 157621 = true := by decide +kernel
theorem scan187651 : batch 187651 = true := by decide +kernel
theorem scan277741 : batch 277741 = true := by decide +kernel
theorem scan307771 : batch 307771 = true := by decide +kernel
theorem scan337801 : batch 337801 = true := by decide +kernel
theorem scan397861 : batch 397861 = true := by decide +kernel
theorem scan487951 : batch 487951 = true := by decide +kernel
theorem scan42121 : batch 42121 = true := by decide +kernel
theorem scan72151 : batch 72151 = true := by decide +kernel
theorem scan102181 : batch 102181 = true := by decide +kernel
theorem scan162241 : batch 162241 = true := by decide +kernel
theorem scan252331 : batch 252331 = true := by decide +kernel
theorem scan342421 : batch 342421 = true := by decide +kernel
theorem scan402481 : batch 402481 = true := by decide +kernel
theorem scan432511 : batch 432511 = true := by decide +kernel
theorem scan462541 : batch 462541 = true := by decide +kernel
theorem scan44431 : batch 44431 = true := by decide +kernel
theorem scan134521 : batch 134521 = true := by decide +kernel
theorem scan224611 : batch 224611 = true := by decide +kernel
theorem scan284671 : batch 284671 = true := by decide +kernel
theorem scan314701 : batch 314701 = true := by decide +kernel
theorem scan344731 : batch 344731 = true := by decide +kernel
theorem scan434821 : batch 434821 = true := by decide +kernel
theorem scan464851 : batch 464851 = true := by decide +kernel
theorem scan494881 : batch 494881 = true := by decide +kernel
theorem scan55981 : batch 55981 = true := by decide +kernel
theorem scan146071 : batch 146071 = true := by decide +kernel
theorem scan206131 : batch 206131 = true := by decide +kernel
theorem scan236161 : batch 236161 = true := by decide +kernel
theorem scan266191 : batch 266191 = true := by decide +kernel
theorem scan356281 : batch 356281 = true := by decide +kernel
theorem scan386311 : batch 386311 = true := by decide +kernel
theorem scan416341 : batch 416341 = true := by decide +kernel
theorem scan476401 : batch 476401 = true := by decide +kernel
theorem scan28261 : batch 28261 = true := by decide +kernel
theorem scan88321 : batch 88321 = true := by decide +kernel
theorem scan118351 : batch 118351 = true := by decide +kernel
theorem scan148381 : batch 148381 = true := by decide +kernel
theorem scan238471 : batch 238471 = true := by decide +kernel
theorem scan268501 : batch 268501 = true := by decide +kernel
theorem scan298531 : batch 298531 = true := by decide +kernel
theorem scan358591 : batch 358591 = true := by decide +kernel
theorem scan448681 : batch 448681 = true := by decide +kernel
theorem scan31411 : batch 31411 = true := by decide +kernel
theorem scan61441 : batch 61441 = true := by decide +kernel
theorem scan91471 : batch 91471 = true := by decide +kernel
theorem scan151531 : batch 151531 = true := by decide +kernel
theorem scan241621 : batch 241621 = true := by decide +kernel
theorem scan331711 : batch 331711 = true := by decide +kernel
theorem scan391771 : batch 391771 = true := by decide +kernel
theorem scan421801 : batch 421801 = true := by decide +kernel
theorem scan451831 : batch 451831 = true := by decide +kernel
theorem scan33721 : batch 33721 = true := by decide +kernel
theorem scan123811 : batch 123811 = true := by decide +kernel
theorem scan213901 : batch 213901 = true := by decide +kernel
theorem scan273961 : batch 273961 = true := by decide +kernel
theorem scan303991 : batch 303991 = true := by decide +kernel
theorem scan334021 : batch 334021 = true := by decide +kernel
theorem scan424111 : batch 424111 = true := by decide +kernel
theorem scan454141 : batch 454141 = true := by decide +kernel
theorem scan484171 : batch 484171 = true := by decide +kernel
theorem scan38341 : batch 38341 = true := by decide +kernel
theorem scan68371 : batch 68371 = true := by decide +kernel
theorem scan98401 : batch 98401 = true := by decide +kernel
theorem scan188491 : batch 188491 = true := by decide +kernel
theorem scan218521 : batch 218521 = true := by decide +kernel
theorem scan248551 : batch 248551 = true := by decide +kernel
theorem scan308611 : batch 308611 = true := by decide +kernel
theorem scan398701 : batch 398701 = true := by decide +kernel
theorem scan488791 : batch 488791 = true := by decide +kernel
theorem scan70681 : batch 70681 = true := by decide +kernel
theorem scan100711 : batch 100711 = true := by decide +kernel
theorem scan130741 : batch 130741 = true := by decide +kernel
theorem scan190801 : batch 190801 = true := by decide +kernel
theorem scan280891 : batch 280891 = true := by decide +kernel
theorem scan370981 : batch 370981 = true := by decide +kernel
theorem scan431041 : batch 431041 = true := by decide +kernel
theorem scan461071 : batch 461071 = true := by decide +kernel
theorem scan491101 : batch 491101 = true := by decide +kernel
theorem scan12931 : batch 12931 = true := by decide +kernel
theorem scan72991 : batch 72991 = true := by decide +kernel
theorem scan163081 : batch 163081 = true := by decide +kernel
theorem scan253171 : batch 253171 = true := by decide +kernel
theorem scan313231 : batch 313231 = true := by decide +kernel
theorem scan343261 : batch 343261 = true := by decide +kernel
theorem scan373291 : batch 373291 = true := by decide +kernel
theorem scan463381 : batch 463381 = true := by decide +kernel
theorem scan493411 : batch 493411 = true := by decide +kernel
theorem scan17551 : batch 17551 = true := by decide +kernel
theorem scan77611 : batch 77611 = true := by decide +kernel
theorem scan107641 : batch 107641 = true := by decide +kernel
theorem scan137671 : batch 137671 = true := by decide +kernel
theorem scan227761 : batch 227761 = true := by decide +kernel
theorem scan257791 : batch 257791 = true := by decide +kernel
theorem scan287821 : batch 287821 = true := by decide +kernel
theorem scan347881 : batch 347881 = true := by decide +kernel
theorem scan437971 : batch 437971 = true := by decide +kernel
theorem scan19861 : batch 19861 = true := by decide +kernel
theorem scan109951 : batch 109951 = true := by decide +kernel
theorem scan139981 : batch 139981 = true := by decide +kernel
theorem scan170011 : batch 170011 = true := by decide +kernel
theorem scan230071 : batch 230071 = true := by decide +kernel
theorem scan320161 : batch 320161 = true := by decide +kernel
theorem scan410251 : batch 410251 = true := by decide +kernel
theorem scan470311 : batch 470311 = true := by decide +kernel
theorem scan500341 : batch 500341 = true := by decide +kernel
theorem scan63961 : batch 63961 = true := by decide +kernel
theorem scan124021 : batch 124021 = true := by decide +kernel
theorem scan154051 : batch 154051 = true := by decide +kernel
theorem scan184081 : batch 184081 = true := by decide +kernel
theorem scan274171 : batch 274171 = true := by decide +kernel
theorem scan304201 : batch 304201 = true := by decide +kernel
theorem scan334231 : batch 334231 = true := by decide +kernel
theorem scan394291 : batch 394291 = true := by decide +kernel
theorem scan484381 : batch 484381 = true := by decide +kernel
theorem scan6211 : batch 6211 = true := by decide +kernel
theorem scan36241 : batch 36241 = true := by decide +kernel
theorem scan66271 : batch 66271 = true := by decide +kernel
theorem scan156361 : batch 156361 = true := by decide +kernel
theorem scan186391 : batch 186391 = true := by decide +kernel
theorem scan216421 : batch 216421 = true := by decide +kernel
theorem scan276481 : batch 276481 = true := by decide +kernel
theorem scan366571 : batch 366571 = true := by decide +kernel
theorem scan456661 : batch 456661 = true := by decide +kernel
theorem scan77821 : batch 77821 = true := by decide +kernel
theorem scan107851 : batch 107851 = true := by decide +kernel
theorem scan137881 : batch 137881 = true := by decide +kernel
theorem scan197941 : batch 197941 = true := by decide +kernel
theorem scan288031 : batch 288031 = true := by decide +kernel
theorem scan378121 : batch 378121 = true := by decide +kernel
theorem scan438181 : batch 438181 = true := by decide +kernel
theorem scan468211 : batch 468211 = true := by decide +kernel
theorem scan498241 : batch 498241 = true := by decide +kernel
theorem scan20071 : batch 20071 = true := by decide +kernel
theorem scan80131 : batch 80131 = true := by decide +kernel
theorem scan170221 : batch 170221 = true := by decide +kernel
theorem scan260311 : batch 260311 = true := by decide +kernel
theorem scan320371 : batch 320371 = true := by decide +kernel
theorem scan350401 : batch 350401 = true := by decide +kernel
theorem scan380431 : batch 380431 = true := by decide +kernel
theorem scan470521 : batch 470521 = true := by decide +kernel
theorem scan500551 : batch 500551 = true := by decide +kernel
theorem scan24691 : batch 24691 = true := by decide +kernel
theorem scan84751 : batch 84751 = true := by decide +kernel
theorem scan114781 : batch 114781 = true := by decide +kernel
theorem scan144811 : batch 144811 = true := by decide +kernel
theorem scan234901 : batch 234901 = true := by decide +kernel
theorem scan264931 : batch 264931 = true := by decide +kernel
theorem scan294961 : batch 294961 = true := by decide +kernel
theorem scan355021 : batch 355021 = true := by decide +kernel
theorem scan445111 : batch 445111 = true := by decide +kernel
theorem scan27001 : batch 27001 = true := by decide +kernel
theorem scan117091 : batch 117091 = true := by decide +kernel
theorem scan147121 : batch 147121 = true := by decide +kernel
theorem scan177151 : batch 177151 = true := by decide +kernel
theorem scan237211 : batch 237211 = true := by decide +kernel
theorem scan327301 : batch 327301 = true := by decide +kernel
theorem scan417391 : batch 417391 = true := by decide +kernel
theorem scan477451 : batch 477451 = true := by decide +kernel
theorem scan507481 : batch 507481 = true := by decide +kernel
theorem scan29311 : batch 29311 = true := by decide +kernel
theorem scan59341 : batch 59341 = true := by decide +kernel
theorem scan119401 : batch 119401 = true := by decide +kernel
theorem scan209491 : batch 209491 = true := by decide +kernel
theorem scan299581 : batch 299581 = true := by decide +kernel
theorem scan359641 : batch 359641 = true := by decide +kernel
theorem scan389671 : batch 389671 = true := by decide +kernel
theorem scan419701 : batch 419701 = true := by decide +kernel
theorem scan509791 : batch 509791 = true := by decide +kernel
theorem scan4111 : batch 4111 = true := by decide +kernel
theorem scan34141 : batch 34141 = true := by decide +kernel
theorem scan124231 : batch 124231 = true := by decide +kernel
theorem scan154261 : batch 154261 = true := by decide +kernel
theorem scan184291 : batch 184291 = true := by decide +kernel
theorem scan244351 : batch 244351 = true := by decide +kernel
theorem scan334441 : batch 334441 = true := by decide +kernel
theorem scan424531 : batch 424531 = true := by decide +kernel
theorem scan484591 : batch 484591 = true := by decide +kernel
theorem scan6421 : batch 6421 = true := by decide +kernel
theorem scan36451 : batch 36451 = true := by decide +kernel
theorem scan66481 : batch 66481 = true := by decide +kernel
theorem scan126541 : batch 126541 = true := by decide +kernel
theorem scan216631 : batch 216631 = true := by decide +kernel
theorem scan306721 : batch 306721 = true := by decide +kernel
theorem scan366781 : batch 366781 = true := by decide +kernel
theorem scan396811 : batch 396811 = true := by decide +kernel
theorem scan426841 : batch 426841 = true := by decide +kernel
theorem scan71101 : batch 71101 = true := by decide +kernel
theorem scan131161 : batch 131161 = true := by decide +kernel
theorem scan161191 : batch 161191 = true := by decide +kernel
theorem scan191221 : batch 191221 = true := by decide +kernel
theorem scan281311 : batch 281311 = true := by decide +kernel
theorem scan311341 : batch 311341 = true := by decide +kernel
theorem scan341371 : batch 341371 = true := by decide +kernel
theorem scan401431 : batch 401431 = true := by decide +kernel
theorem scan491521 : batch 491521 = true := by decide +kernel
theorem scan13351 : batch 13351 = true := by decide +kernel
theorem scan43381 : batch 43381 = true := by decide +kernel
theorem scan73411 : batch 73411 = true := by decide +kernel
theorem scan163501 : batch 163501 = true := by decide +kernel
theorem scan193531 : batch 193531 = true := by decide +kernel
theorem scan223561 : batch 223561 = true := by decide +kernel
theorem scan283621 : batch 283621 = true := by decide +kernel
theorem scan373711 : batch 373711 = true := by decide +kernel
theorem scan463801 : batch 463801 = true := by decide +kernel
theorem scan45691 : batch 45691 = true := by decide +kernel
theorem scan75721 : batch 75721 = true := by decide +kernel
theorem scan105751 : batch 105751 = true := by decide +kernel
theorem scan165811 : batch 165811 = true := by decide +kernel
theorem scan255901 : batch 255901 = true := by decide +kernel
theorem scan345991 : batch 345991 = true := by decide +kernel
theorem scan406051 : batch 406051 = true := by decide +kernel
theorem scan436081 : batch 436081 = true := by decide +kernel
theorem scan466111 : batch 466111 = true := by decide +kernel
theorem scan20281 : batch 20281 = true := by decide +kernel
theorem scan110371 : batch 110371 = true := by decide +kernel
theorem scan170431 : batch 170431 = true := by decide +kernel
theorem scan200461 : batch 200461 = true := by decide +kernel
theorem scan230491 : batch 230491 = true := by decide +kernel
theorem scan320581 : batch 320581 = true := by decide +kernel
theorem scan350611 : batch 350611 = true := by decide +kernel
theorem scan380641 : batch 380641 = true := by decide +kernel
theorem scan440701 : batch 440701 = true := by decide +kernel
theorem scan52621 : batch 52621 = true := by decide +kernel
theorem scan82651 : batch 82651 = true := by decide +kernel
theorem scan112681 : batch 112681 = true := by decide +kernel
theorem scan202771 : batch 202771 = true := by decide +kernel
theorem scan232801 : batch 232801 = true := by decide +kernel
theorem scan262831 : batch 262831 = true := by decide +kernel
theorem scan322891 : batch 322891 = true := by decide +kernel
theorem scan412981 : batch 412981 = true := by decide +kernel
theorem scan503071 : batch 503071 = true := by decide +kernel
theorem scan6841 : batch 6841 = true := by decide +kernel
theorem scan66901 : batch 66901 = true := by decide +kernel
theorem scan96931 : batch 96931 = true := by decide +kernel
theorem scan126961 : batch 126961 = true := by decide +kernel
theorem scan217051 : batch 217051 = true := by decide +kernel
theorem scan247081 : batch 247081 = true := by decide +kernel
theorem scan277111 : batch 277111 = true := by decide +kernel
theorem scan337171 : batch 337171 = true := by decide +kernel
theorem scan427261 : batch 427261 = true := by decide +kernel
theorem scan9151 : batch 9151 = true := by decide +kernel
theorem scan99241 : batch 99241 = true := by decide +kernel
theorem scan129271 : batch 129271 = true := by decide +kernel
theorem scan159301 : batch 159301 = true := by decide +kernel
theorem scan219361 : batch 219361 = true := by decide +kernel
theorem scan309451 : batch 309451 = true := by decide +kernel
theorem scan399541 : batch 399541 = true := by decide +kernel
theorem scan459601 : batch 459601 = true := by decide +kernel
theorem scan489631 : batch 489631 = true := by decide +kernel
theorem scan73831 : batch 73831 = true := by decide +kernel
theorem scan163921 : batch 163921 = true := by decide +kernel
theorem scan223981 : batch 223981 = true := by decide +kernel
theorem scan254011 : batch 254011 = true := by decide +kernel
theorem scan284041 : batch 284041 = true := by decide +kernel
theorem scan374131 : batch 374131 = true := by decide +kernel
theorem scan404161 : batch 404161 = true := by decide +kernel
theorem scan434191 : batch 434191 = true := by decide +kernel
theorem scan494251 : batch 494251 = true := by decide +kernel
theorem scan46111 : batch 46111 = true := by decide +kernel
theorem scan106171 : batch 106171 = true := by decide +kernel
theorem scan136201 : batch 136201 = true := by decide +kernel
theorem scan166231 : batch 166231 = true := by decide +kernel
theorem scan256321 : batch 256321 = true := by decide +kernel
theorem scan286351 : batch 286351 = true := by decide +kernel
theorem scan316381 : batch 316381 = true := by decide +kernel
theorem scan376441 : batch 376441 = true := by decide +kernel
theorem scan466531 : batch 466531 = true := by decide +kernel
theorem scan18391 : batch 18391 = true := by decide +kernel
theorem scan48421 : batch 48421 = true := by decide +kernel
theorem scan138511 : batch 138511 = true := by decide +kernel
theorem scan168541 : batch 168541 = true := by decide +kernel
theorem scan198571 : batch 198571 = true := by decide +kernel
theorem scan258631 : batch 258631 = true := by decide +kernel
theorem scan348721 : batch 348721 = true := by decide +kernel
theorem scan438811 : batch 438811 = true := by decide +kernel
theorem scan498871 : batch 498871 = true := by decide +kernel
theorem scan23011 : batch 23011 = true := by decide +kernel
theorem scan113101 : batch 113101 = true := by decide +kernel
theorem scan203191 : batch 203191 = true := by decide +kernel
theorem scan263251 : batch 263251 = true := by decide +kernel
theorem scan293281 : batch 293281 = true := by decide +kernel
theorem scan323311 : batch 323311 = true := by decide +kernel
theorem scan413401 : batch 413401 = true := by decide +kernel
theorem scan443431 : batch 443431 = true := by decide +kernel
theorem scan473461 : batch 473461 = true := by decide +kernel
theorem scan85381 : batch 85381 = true := by decide +kernel
theorem scan145441 : batch 145441 = true := by decide +kernel
theorem scan175471 : batch 175471 = true := by decide +kernel
theorem scan205501 : batch 205501 = true := by decide +kernel
theorem scan295591 : batch 295591 = true := by decide +kernel
theorem scan325621 : batch 325621 = true := by decide +kernel
theorem scan355651 : batch 355651 = true := by decide +kernel
theorem scan415711 : batch 415711 = true := by decide +kernel
theorem scan505801 : batch 505801 = true := by decide +kernel

theorem checked : complete 121 = true := by
  unfold complete
  rw [expand]
  exact cons scan30151 (cons scan120241 (cons scan210331 (cons scan270391 (
    cons scan300421 (cons scan330451 (cons scan420541 (cons scan450571 (
    cons scan480601 (cons scan2431 (cons scan92521 (cons scan152581 (
    cons scan182611 (cons scan212641 (cons scan302731 (cons scan332761 (
    cons scan362791 (cons scan422851 (cons scan34771 (cons scan64801 (
    cons scan94831 (cons scan184921 (cons scan214951 (cons scan244981 (
    cons scan305041 (cons scan395131 (cons scan485221 (cons scan9361 (
    cons scan69421 (cons scan159511 (cons scan249601 (cons scan309661 (
    cons scan339691 (cons scan369721 (cons scan459811 (cons scan489841 (
    cons scan41701 (cons scan131791 (cons scan191851 (cons scan221881 (
    cons scan251911 (cons scan342001 (cons scan372031 (cons scan402061 (
    cons scan462121 (cons scan53251 (cons scan113311 (cons scan143341 (
    cons scan173371 (cons scan263461 (cons scan293491 (cons scan323521 (
    cons scan383581 (cons scan473671 (cons scan25531 (cons scan55561 (
    cons scan145651 (cons scan175681 (cons scan205711 (cons scan265771 (
    cons scan355861 (cons scan445951 (cons scan506011 (cons scan2851 (
    cons scan32881 (cons scan62911 (cons scan122971 (cons scan213061 (
    cons scan303151 (cons scan363211 (cons scan393241 (cons scan423271 (
    cons scan5161 (cons scan95251 (cons scan185341 (cons scan245401 (
    cons scan275431 (cons scan305461 (cons scan395551 (cons scan425581 (
    cons scan455611 (cons scan67531 (cons scan127591 (cons scan157621 (
    cons scan187651 (cons scan277741 (cons scan307771 (cons scan337801 (
    cons scan397861 (cons scan487951 (cons scan42121 (cons scan72151 (
    cons scan102181 (cons scan162241 (cons scan252331 (cons scan342421 (
    cons scan402481 (cons scan432511 (cons scan462541 (cons scan44431 (
    cons scan134521 (cons scan224611 (cons scan284671 (cons scan314701 (
    cons scan344731 (cons scan434821 (cons scan464851 (cons scan494881 (
    cons scan55981 (cons scan146071 (cons scan206131 (cons scan236161 (
    cons scan266191 (cons scan356281 (cons scan386311 (cons scan416341 (
    cons scan476401 (cons scan28261 (cons scan88321 (cons scan118351 (
    cons scan148381 (cons scan238471 (cons scan268501 (cons scan298531 (
    cons scan358591 (cons scan448681 (cons scan31411 (cons scan61441 (
    cons scan91471 (cons scan151531 (cons scan241621 (cons scan331711 (
    cons scan391771 (cons scan421801 (cons scan451831 (cons scan33721 (
    cons scan123811 (cons scan213901 (cons scan273961 (cons scan303991 (
    cons scan334021 (cons scan424111 (cons scan454141 (cons scan484171 (
    cons scan38341 (cons scan68371 (cons scan98401 (cons scan188491 (
    cons scan218521 (cons scan248551 (cons scan308611 (cons scan398701 (
    cons scan488791 (cons scan70681 (cons scan100711 (cons scan130741 (
    cons scan190801 (cons scan280891 (cons scan370981 (cons scan431041 (
    cons scan461071 (cons scan491101 (cons scan12931 (cons scan72991 (
    cons scan163081 (cons scan253171 (cons scan313231 (cons scan343261 (
    cons scan373291 (cons scan463381 (cons scan493411 (cons scan17551 (
    cons scan77611 (cons scan107641 (cons scan137671 (cons scan227761 (
    cons scan257791 (cons scan287821 (cons scan347881 (cons scan437971 (
    cons scan19861 (cons scan109951 (cons scan139981 (cons scan170011 (
    cons scan230071 (cons scan320161 (cons scan410251 (cons scan470311 (
    cons scan500341 (cons scan63961 (cons scan124021 (cons scan154051 (
    cons scan184081 (cons scan274171 (cons scan304201 (cons scan334231 (
    cons scan394291 (cons scan484381 (cons scan6211 (cons scan36241 (
    cons scan66271 (cons scan156361 (cons scan186391 (cons scan216421 (
    cons scan276481 (cons scan366571 (cons scan456661 (cons scan77821 (
    cons scan107851 (cons scan137881 (cons scan197941 (cons scan288031 (
    cons scan378121 (cons scan438181 (cons scan468211 (cons scan498241 (
    cons scan20071 (cons scan80131 (cons scan170221 (cons scan260311 (
    cons scan320371 (cons scan350401 (cons scan380431 (cons scan470521 (
    cons scan500551 (cons scan24691 (cons scan84751 (cons scan114781 (
    cons scan144811 (cons scan234901 (cons scan264931 (cons scan294961 (
    cons scan355021 (cons scan445111 (cons scan27001 (cons scan117091 (
    cons scan147121 (cons scan177151 (cons scan237211 (cons scan327301 (
    cons scan417391 (cons scan477451 (cons scan507481 (cons scan29311 (
    cons scan59341 (cons scan119401 (cons scan209491 (cons scan299581 (
    cons scan359641 (cons scan389671 (cons scan419701 (cons scan509791 (
    cons scan4111 (cons scan34141 (cons scan124231 (cons scan154261 (
    cons scan184291 (cons scan244351 (cons scan334441 (cons scan424531 (
    cons scan484591 (cons scan6421 (cons scan36451 (cons scan66481 (
    cons scan126541 (cons scan216631 (cons scan306721 (cons scan366781 (
    cons scan396811 (cons scan426841 (cons scan71101 (cons scan131161 (
    cons scan161191 (cons scan191221 (cons scan281311 (cons scan311341 (
    cons scan341371 (cons scan401431 (cons scan491521 (cons scan13351 (
    cons scan43381 (cons scan73411 (cons scan163501 (cons scan193531 (
    cons scan223561 (cons scan283621 (cons scan373711 (cons scan463801 (
    cons scan45691 (cons scan75721 (cons scan105751 (cons scan165811 (
    cons scan255901 (cons scan345991 (cons scan406051 (cons scan436081 (
    cons scan466111 (cons scan20281 (cons scan110371 (cons scan170431 (
    cons scan200461 (cons scan230491 (cons scan320581 (cons scan350611 (
    cons scan380641 (cons scan440701 (cons scan52621 (cons scan82651 (
    cons scan112681 (cons scan202771 (cons scan232801 (cons scan262831 (
    cons scan322891 (cons scan412981 (cons scan503071 (cons scan6841 (
    cons scan66901 (cons scan96931 (cons scan126961 (cons scan217051 (
    cons scan247081 (cons scan277111 (cons scan337171 (cons scan427261 (
    cons scan9151 (cons scan99241 (cons scan129271 (cons scan159301 (
    cons scan219361 (cons scan309451 (cons scan399541 (cons scan459601 (
    cons scan489631 (cons scan73831 (cons scan163921 (cons scan223981 (
    cons scan254011 (cons scan284041 (cons scan374131 (cons scan404161 (
    cons scan434191 (cons scan494251 (cons scan46111 (cons scan106171 (
    cons scan136201 (cons scan166231 (cons scan256321 (cons scan286351 (
    cons scan316381 (cons scan376441 (cons scan466531 (cons scan18391 (
    cons scan48421 (cons scan138511 (cons scan168541 (cons scan198571 (
    cons scan258631 (cons scan348721 (cons scan438811 (cons scan498871 (
    cons scan23011 (cons scan113101 (cons scan203191 (cons scan263251 (
    cons scan293281 (cons scan323311 (cons scan413401 (cons scan443431 (
    cons scan473461 (cons scan85381 (cons scan145441 (cons scan175471 (
    cons scan205501 (cons scan295591 (cons scan325621 (cons scan355651 (
    cons scan415711 (cons scan505801 (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Oct.Shift.Sweep.B121
