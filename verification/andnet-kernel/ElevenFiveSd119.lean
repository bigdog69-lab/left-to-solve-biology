import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21420 (r : Model) : Yes (asgn r) (seeds 21420) :=
  moveClause r 21420 (sparseMask 0x2eb92ebc2ebe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6264 r) rfl
  let h1 := pos h (eq6263 r) rfl
  let h2 := neg h (eq6262 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21422 (r : Model) : Yes (asgn r) (seeds 21422) :=
  moveClause r 21422 (sparseMask 0x92ebf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6265 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed21423 (r : Model) : Yes (asgn r) (seeds 21423) :=
  moveClause r 21423 (sparseMask 0x302ebf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6265 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2

theorem seed21424 (r : Model) : Yes (asgn r) (seeds 21424) :=
  moveClause r 21424 (sparseMask 0xa002f2ec0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6265 r) rfl
  let h1 := pos h (eq6 r) rfl
  let h2 := neg h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21425 (r : Model) : Yes (asgn r) (seeds 21425) :=
  moveClause r 21425 (sparseMask 0x2ebf2ec1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6266 r) rfl
  let h1 := neg h (eq6265 r) rfl
  h0.1 h1

theorem seed21426 (r : Model) : Yes (asgn r) (seeds 21426) :=
  moveClause r 21426 (sparseMask 0x2ebe2ec1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6266 r) rfl
  let h1 := pos h (eq6264 r) rfl
  h1 h0.2

theorem seed21427 (r : Model) : Yes (asgn r) (seeds 21427) :=
  moveClause r 21427 (sparseMask 0x2ebd2ec02ec2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6266 r) rfl
  let h1 := pos h (eq6265 r) rfl
  let h2 := neg h (eq6264 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21429 (r : Model) : Yes (asgn r) (seeds 21429) :=
  moveClause r 21429 (sparseMask 0xf2ec3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6267 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed21430 (r : Model) : Yes (asgn r) (seeds 21430) :=
  moveClause r 21430 (sparseMask 0x3a2ec3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6267 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2

theorem seed21431 (r : Model) : Yes (asgn r) (seeds 21431) :=
  moveClause r 21431 (sparseMask 0x1000392ec4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6267 r) rfl
  let h1 := pos h (eq9 r) rfl
  let h2 := neg h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21432 (r : Model) : Yes (asgn r) (seeds 21432) :=
  moveClause r 21432 (sparseMask 0x2ec22ec5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6268 r) rfl
  let h1 := pos h (eq6266 r) rfl
  h1 h0.2

theorem seed21433 (r : Model) : Yes (asgn r) (seeds 21433) :=
  moveClause r 21433 (sparseMask 0x2ec12ec42ec6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6268 r) rfl
  let h1 := pos h (eq6267 r) rfl
  let h2 := neg h (eq6266 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21435 (r : Model) : Yes (asgn r) (seeds 21435) :=
  moveClause r 21435 (sparseMask 0x152ec7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6269 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed21436 (r : Model) : Yes (asgn r) (seeds 21436) :=
  moveClause r 21436 (sparseMask 0x442ec7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6269 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2

theorem seed21437 (r : Model) : Yes (asgn r) (seeds 21437) :=
  moveClause r 21437 (sparseMask 0x1600432ec8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6269 r) rfl
  let h1 := pos h (eq12 r) rfl
  let h2 := neg h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21438 (r : Model) : Yes (asgn r) (seeds 21438) :=
  moveClause r 21438 (sparseMask 0x2ec72ec9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6270 r) rfl
  let h1 := neg h (eq6269 r) rfl
  h0.1 h1

theorem seed21439 (r : Model) : Yes (asgn r) (seeds 21439) :=
  moveClause r 21439 (sparseMask 0x2ec52ec82eca) (by decide +kernel) fun h =>
  let h0 := pos h (eq6270 r) rfl
  let h1 := pos h (eq6269 r) rfl
  let h2 := neg h (eq6268 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21441 (r : Model) : Yes (asgn r) (seeds 21441) :=
  moveClause r 21441 (sparseMask 0x1b2ecb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6271 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed21442 (r : Model) : Yes (asgn r) (seeds 21442) :=
  moveClause r 21442 (sparseMask 0x4e2ecb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6271 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2

theorem seed21443 (r : Model) : Yes (asgn r) (seeds 21443) :=
  moveClause r 21443 (sparseMask 0x2ec92ecc2ece) (by decide +kernel) fun h =>
  let h0 := pos h (eq6272 r) rfl
  let h1 := pos h (eq6271 r) rfl
  let h2 := neg h (eq6270 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21445 (r : Model) : Yes (asgn r) (seeds 21445) :=
  moveClause r 21445 (sparseMask 0x212ecf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6273 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed21446 (r : Model) : Yes (asgn r) (seeds 21446) :=
  moveClause r 21446 (sparseMask 0x582ecf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6273 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2

theorem seed21447 (r : Model) : Yes (asgn r) (seeds 21447) :=
  moveClause r 21447 (sparseMask 0x2ecd2ed02ed2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6274 r) rfl
  let h1 := pos h (eq6273 r) rfl
  let h2 := neg h (eq6272 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21450 (r : Model) : Yes (asgn r) (seeds 21450) :=
  moveClause r 21450 (sparseMask 0x6d2ed3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6277 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.1 h1

theorem seed21452 (r : Model) : Yes (asgn r) (seeds 21452) :=
  moveClause r 21452 (sparseMask 0x3352ed5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6278 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed21453 (r : Model) : Yes (asgn r) (seeds 21453) :=
  moveClause r 21453 (sparseMask 0x2282ed5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6278 r) rfl
  let h1 := pos h (eq277 r) rfl
  h1 h0.2

theorem seed21454 (r : Model) : Yes (asgn r) (seeds 21454) :=
  moveClause r 21454 (sparseMask 0x22703362ed6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6278 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := neg h (eq277 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21455 (r : Model) : Yes (asgn r) (seeds 21455) :=
  moveClause r 21455 (sparseMask 0x2ed52ed7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6279 r) rfl
  let h1 := neg h (eq6278 r) rfl
  h0.1 h1

theorem seed21456 (r : Model) : Yes (asgn r) (seeds 21456) :=
  moveClause r 21456 (sparseMask 0x2ed42ed62ed8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6279 r) rfl
  let h1 := pos h (eq6278 r) rfl
  let h2 := pos h (eq6277 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21458 (r : Model) : Yes (asgn r) (seeds 21458) :=
  moveClause r 21458 (sparseMask 0x3572ed9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6280 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed21459 (r : Model) : Yes (asgn r) (seeds 21459) :=
  moveClause r 21459 (sparseMask 0x24a2ed9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6280 r) rfl
  let h1 := pos h (eq294 r) rfl
  h1 h0.2

theorem seed21460 (r : Model) : Yes (asgn r) (seeds 21460) :=
  moveClause r 21460 (sparseMask 0x24903582eda) (by decide +kernel) fun h =>
  let h0 := pos h (eq6280 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := neg h (eq294 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21461 (r : Model) : Yes (asgn r) (seeds 21461) :=
  moveClause r 21461 (sparseMask 0x2ed92edb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6281 r) rfl
  let h1 := neg h (eq6280 r) rfl
  h0.1 h1

theorem seed21462 (r : Model) : Yes (asgn r) (seeds 21462) :=
  moveClause r 21462 (sparseMask 0x2ed82edb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6281 r) rfl
  let h1 := pos h (eq6279 r) rfl
  h1 h0.2

theorem seed21463 (r : Model) : Yes (asgn r) (seeds 21463) :=
  moveClause r 21463 (sparseMask 0x2ed72eda2edc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6281 r) rfl
  let h1 := pos h (eq6280 r) rfl
  let h2 := neg h (eq6279 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21465 (r : Model) : Yes (asgn r) (seeds 21465) :=
  moveClause r 21465 (sparseMask 0x2d2edd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6282 r) rfl
  let h1 := neg h (eq24 r) rfl
  h0.1 h1

theorem seed21466 (r : Model) : Yes (asgn r) (seeds 21466) :=
  moveClause r 21466 (sparseMask 0x8c2edd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6282 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2

theorem seed21467 (r : Model) : Yes (asgn r) (seeds 21467) :=
  moveClause r 21467 (sparseMask 0x2e008b2ede) (by decide +kernel) fun h =>
  let h0 := pos h (eq6282 r) rfl
  let h1 := pos h (eq24 r) rfl
  let h2 := neg h (eq71 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21468 (r : Model) : Yes (asgn r) (seeds 21468) :=
  moveClause r 21468 (sparseMask 0x2edd2edf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6283 r) rfl
  let h1 := neg h (eq6282 r) rfl
  h0.1 h1

theorem seed21469 (r : Model) : Yes (asgn r) (seeds 21469) :=
  moveClause r 21469 (sparseMask 0x2edc2edf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6283 r) rfl
  let h1 := pos h (eq6281 r) rfl
  h1 h0.2

theorem seed21470 (r : Model) : Yes (asgn r) (seeds 21470) :=
  moveClause r 21470 (sparseMask 0x2edb2ede2ee0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6283 r) rfl
  let h1 := pos h (eq6282 r) rfl
  let h2 := neg h (eq6281 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21472 (r : Model) : Yes (asgn r) (seeds 21472) :=
  moveClause r 21472 (sparseMask 0x372ee1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6284 r) rfl
  let h1 := neg h (eq29 r) rfl
  h0.1 h1

theorem seed21473 (r : Model) : Yes (asgn r) (seeds 21473) :=
  moveClause r 21473 (sparseMask 0x902ee1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6284 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2

theorem seed21474 (r : Model) : Yes (asgn r) (seeds 21474) :=
  moveClause r 21474 (sparseMask 0x38008f2ee2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6284 r) rfl
  let h1 := pos h (eq29 r) rfl
  let h2 := neg h (eq73 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21475 (r : Model) : Yes (asgn r) (seeds 21475) :=
  moveClause r 21475 (sparseMask 0x2ee12ee3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6285 r) rfl
  let h1 := neg h (eq6284 r) rfl
  h0.1 h1

theorem seed21476 (r : Model) : Yes (asgn r) (seeds 21476) :=
  moveClause r 21476 (sparseMask 0x2ee02ee3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6285 r) rfl
  let h1 := pos h (eq6283 r) rfl
  h1 h0.2

theorem seed21477 (r : Model) : Yes (asgn r) (seeds 21477) :=
  moveClause r 21477 (sparseMask 0x2edf2ee22ee4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6285 r) rfl
  let h1 := pos h (eq6284 r) rfl
  let h2 := neg h (eq6283 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21479 (r : Model) : Yes (asgn r) (seeds 21479) :=
  moveClause r 21479 (sparseMask 0x412ee5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6286 r) rfl
  let h1 := neg h (eq34 r) rfl
  h0.1 h1

theorem seed21480 (r : Model) : Yes (asgn r) (seeds 21480) :=
  moveClause r 21480 (sparseMask 0x942ee5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6286 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2

theorem seed21481 (r : Model) : Yes (asgn r) (seeds 21481) :=
  moveClause r 21481 (sparseMask 0x4200932ee6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6286 r) rfl
  let h1 := pos h (eq34 r) rfl
  let h2 := neg h (eq75 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21482 (r : Model) : Yes (asgn r) (seeds 21482) :=
  moveClause r 21482 (sparseMask 0x2ee52ee7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6287 r) rfl
  let h1 := neg h (eq6286 r) rfl
  h0.1 h1

theorem seed21483 (r : Model) : Yes (asgn r) (seeds 21483) :=
  moveClause r 21483 (sparseMask 0x2ee42ee7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6287 r) rfl
  let h1 := pos h (eq6285 r) rfl
  h1 h0.2

theorem seed21484 (r : Model) : Yes (asgn r) (seeds 21484) :=
  moveClause r 21484 (sparseMask 0x2ee32ee62ee8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6287 r) rfl
  let h1 := pos h (eq6286 r) rfl
  let h2 := neg h (eq6285 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21486 (r : Model) : Yes (asgn r) (seeds 21486) :=
  moveClause r 21486 (sparseMask 0x4b2ee9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6288 r) rfl
  let h1 := neg h (eq39 r) rfl
  h0.1 h1

theorem seed21487 (r : Model) : Yes (asgn r) (seeds 21487) :=
  moveClause r 21487 (sparseMask 0x982ee9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6288 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2

theorem seed21488 (r : Model) : Yes (asgn r) (seeds 21488) :=
  moveClause r 21488 (sparseMask 0x4c00972eea) (by decide +kernel) fun h =>
  let h0 := pos h (eq6288 r) rfl
  let h1 := pos h (eq39 r) rfl
  let h2 := neg h (eq77 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21489 (r : Model) : Yes (asgn r) (seeds 21489) :=
  moveClause r 21489 (sparseMask 0x2ee92eeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6289 r) rfl
  let h1 := neg h (eq6288 r) rfl
  h0.1 h1

theorem seed21490 (r : Model) : Yes (asgn r) (seeds 21490) :=
  moveClause r 21490 (sparseMask 0x2ee82eeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6289 r) rfl
  let h1 := pos h (eq6287 r) rfl
  h1 h0.2

theorem seed21491 (r : Model) : Yes (asgn r) (seeds 21491) :=
  moveClause r 21491 (sparseMask 0x2ee72eea2eec) (by decide +kernel) fun h =>
  let h0 := pos h (eq6289 r) rfl
  let h1 := pos h (eq6288 r) rfl
  let h2 := neg h (eq6287 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21493 (r : Model) : Yes (asgn r) (seeds 21493) :=
  moveClause r 21493 (sparseMask 0x552eed) (by decide +kernel) fun h =>
  let h0 := neg h (eq6290 r) rfl
  let h1 := neg h (eq44 r) rfl
  h0.1 h1

theorem seed21494 (r : Model) : Yes (asgn r) (seeds 21494) :=
  moveClause r 21494 (sparseMask 0x9c2eed) (by decide +kernel) fun h =>
  let h0 := neg h (eq6290 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2

theorem seed21495 (r : Model) : Yes (asgn r) (seeds 21495) :=
  moveClause r 21495 (sparseMask 0x56009b2eee) (by decide +kernel) fun h =>
  let h0 := pos h (eq6290 r) rfl
  let h1 := pos h (eq44 r) rfl
  let h2 := neg h (eq79 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21496 (r : Model) : Yes (asgn r) (seeds 21496) :=
  moveClause r 21496 (sparseMask 0x2eed2eef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6291 r) rfl
  let h1 := neg h (eq6290 r) rfl
  h0.1 h1

theorem seed21497 (r : Model) : Yes (asgn r) (seeds 21497) :=
  moveClause r 21497 (sparseMask 0x2eec2eef) (by decide +kernel) fun h =>
  let h0 := neg h (eq6291 r) rfl
  let h1 := pos h (eq6289 r) rfl
  h1 h0.2

theorem seed21498 (r : Model) : Yes (asgn r) (seeds 21498) :=
  moveClause r 21498 (sparseMask 0x2eeb2eee2ef0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6291 r) rfl
  let h1 := pos h (eq6290 r) rfl
  let h2 := neg h (eq6289 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21500 (r : Model) : Yes (asgn r) (seeds 21500) :=
  moveClause r 21500 (sparseMask 0x5f2ef1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6292 r) rfl
  let h1 := neg h (eq49 r) rfl
  h0.1 h1

theorem seed21501 (r : Model) : Yes (asgn r) (seeds 21501) :=
  moveClause r 21501 (sparseMask 0xa02ef1) (by decide +kernel) fun h =>
  let h0 := neg h (eq6292 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2

theorem seed21502 (r : Model) : Yes (asgn r) (seeds 21502) :=
  moveClause r 21502 (sparseMask 0x60009f2ef2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6292 r) rfl
  let h1 := pos h (eq49 r) rfl
  let h2 := neg h (eq81 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21503 (r : Model) : Yes (asgn r) (seeds 21503) :=
  moveClause r 21503 (sparseMask 0x2ef12ef3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6293 r) rfl
  let h1 := neg h (eq6292 r) rfl
  h0.1 h1

theorem seed21504 (r : Model) : Yes (asgn r) (seeds 21504) :=
  moveClause r 21504 (sparseMask 0x2ef02ef3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6293 r) rfl
  let h1 := pos h (eq6291 r) rfl
  h1 h0.2

theorem seed21505 (r : Model) : Yes (asgn r) (seeds 21505) :=
  moveClause r 21505 (sparseMask 0x2eef2ef22ef4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6293 r) rfl
  let h1 := pos h (eq6292 r) rfl
  let h2 := neg h (eq6291 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21507 (r : Model) : Yes (asgn r) (seeds 21507) :=
  moveClause r 21507 (sparseMask 0x712ef5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6294 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed21508 (r : Model) : Yes (asgn r) (seeds 21508) :=
  moveClause r 21508 (sparseMask 0xa2ef5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6294 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2

theorem seed21509 (r : Model) : Yes (asgn r) (seeds 21509) :=
  moveClause r 21509 (sparseMask 0x900722ef6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6294 r) rfl
  let h1 := pos h (eq58 r) rfl
  let h2 := neg h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21510 (r : Model) : Yes (asgn r) (seeds 21510) :=
  moveClause r 21510 (sparseMask 0x2ef42ef7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6295 r) rfl
  let h1 := pos h (eq6293 r) rfl
  h1 h0.2

theorem seed21511 (r : Model) : Yes (asgn r) (seeds 21511) :=
  moveClause r 21511 (sparseMask 0x2ef32ef62ef8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6295 r) rfl
  let h1 := pos h (eq6294 r) rfl
  let h2 := neg h (eq6293 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21513 (r : Model) : Yes (asgn r) (seeds 21513) :=
  moveClause r 21513 (sparseMask 0x752ef9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6296 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed21514 (r : Model) : Yes (asgn r) (seeds 21514) :=
  moveClause r 21514 (sparseMask 0x102ef9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6296 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2

theorem seed21515 (r : Model) : Yes (asgn r) (seeds 21515) :=
  moveClause r 21515 (sparseMask 0xf00762efa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6296 r) rfl
  let h1 := pos h (eq60 r) rfl
  let h2 := neg h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21516 (r : Model) : Yes (asgn r) (seeds 21516) :=
  moveClause r 21516 (sparseMask 0x2ef92efb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6297 r) rfl
  let h1 := neg h (eq6296 r) rfl
  h0.1 h1

theorem seed21517 (r : Model) : Yes (asgn r) (seeds 21517) :=
  moveClause r 21517 (sparseMask 0x2ef82efb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6297 r) rfl
  let h1 := pos h (eq6295 r) rfl
  h1 h0.2

theorem seed21518 (r : Model) : Yes (asgn r) (seeds 21518) :=
  moveClause r 21518 (sparseMask 0x2ef72efa2efc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6297 r) rfl
  let h1 := pos h (eq6296 r) rfl
  let h2 := neg h (eq6295 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21520 (r : Model) : Yes (asgn r) (seeds 21520) :=
  moveClause r 21520 (sparseMask 0x792efd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6298 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed21521 (r : Model) : Yes (asgn r) (seeds 21521) :=
  moveClause r 21521 (sparseMask 0x162efd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6298 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2

theorem seed21522 (r : Model) : Yes (asgn r) (seeds 21522) :=
  moveClause r 21522 (sparseMask 0x2efc2eff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6299 r) rfl
  let h1 := pos h (eq6297 r) rfl
  h1 h0.2

theorem seed21523 (r : Model) : Yes (asgn r) (seeds 21523) :=
  moveClause r 21523 (sparseMask 0x2efb2efe2f00) (by decide +kernel) fun h =>
  let h0 := pos h (eq6299 r) rfl
  let h1 := pos h (eq6298 r) rfl
  let h2 := neg h (eq6297 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21525 (r : Model) : Yes (asgn r) (seeds 21525) :=
  moveClause r 21525 (sparseMask 0x7d2f01) (by decide +kernel) fun h =>
  let h0 := neg h (eq6300 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed21526 (r : Model) : Yes (asgn r) (seeds 21526) :=
  moveClause r 21526 (sparseMask 0x1c2f01) (by decide +kernel) fun h =>
  let h0 := neg h (eq6300 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2

theorem seed21527 (r : Model) : Yes (asgn r) (seeds 21527) :=
  moveClause r 21527 (sparseMask 0x2f002f03) (by decide +kernel) fun h =>
  let h0 := neg h (eq6301 r) rfl
  let h1 := pos h (eq6299 r) rfl
  h1 h0.2

theorem seed21528 (r : Model) : Yes (asgn r) (seeds 21528) :=
  moveClause r 21528 (sparseMask 0x2eff2f022f04) (by decide +kernel) fun h =>
  let h0 := pos h (eq6301 r) rfl
  let h1 := pos h (eq6300 r) rfl
  let h2 := neg h (eq6299 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21530 (r : Model) : Yes (asgn r) (seeds 21530) :=
  moveClause r 21530 (sparseMask 0x812f05) (by decide +kernel) fun h =>
  let h0 := neg h (eq6302 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed21531 (r : Model) : Yes (asgn r) (seeds 21531) :=
  moveClause r 21531 (sparseMask 0x222f05) (by decide +kernel) fun h =>
  let h0 := neg h (eq6302 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2

theorem seed21532 (r : Model) : Yes (asgn r) (seeds 21532) :=
  moveClause r 21532 (sparseMask 0x2100822f06) (by decide +kernel) fun h =>
  let h0 := pos h (eq6302 r) rfl
  let h1 := pos h (eq66 r) rfl
  let h2 := neg h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21533 (r : Model) : Yes (asgn r) (seeds 21533) :=
  moveClause r 21533 (sparseMask 0x2f052f07) (by decide +kernel) fun h =>
  let h0 := neg h (eq6303 r) rfl
  let h1 := neg h (eq6302 r) rfl
  h0.1 h1

theorem seed21534 (r : Model) : Yes (asgn r) (seeds 21534) :=
  moveClause r 21534 (sparseMask 0x2f042f07) (by decide +kernel) fun h =>
  let h0 := neg h (eq6303 r) rfl
  let h1 := pos h (eq6301 r) rfl
  h1 h0.2

theorem seed21535 (r : Model) : Yes (asgn r) (seeds 21535) :=
  moveClause r 21535 (sparseMask 0x2f032f062f08) (by decide +kernel) fun h =>
  let h0 := pos h (eq6303 r) rfl
  let h1 := pos h (eq6302 r) rfl
  let h2 := neg h (eq6301 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21538 (r : Model) : Yes (asgn r) (seeds 21538) :=
  moveClause r 21538 (sparseMask 0xa72f09) (by decide +kernel) fun h =>
  let h0 := neg h (eq6306 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.1 h1

theorem seed21539 (r : Model) : Yes (asgn r) (seeds 21539) :=
  moveClause r 21539 (sparseMask 0x6e2f09) (by decide +kernel) fun h =>
  let h0 := neg h (eq6306 r) rfl
  let h1 := pos h (eq56 r) rfl
  h1 h0.2

theorem seed21540 (r : Model) : Yes (asgn r) (seeds 21540) :=
  moveClause r 21540 (sparseMask 0x6d00a82f0a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6306 r) rfl
  let h1 := pos h (eq85 r) rfl
  let h2 := neg h (eq56 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21542 (r : Model) : Yes (asgn r) (seeds 21542) :=
  moveClause r 21542 (sparseMask 0x2272f0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6307 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed21543 (r : Model) : Yes (asgn r) (seeds 21543) :=
  moveClause r 21543 (sparseMask 0x2062f0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6307 r) rfl
  let h1 := pos h (eq260 r) rfl
  h1 h0.2

theorem seed21544 (r : Model) : Yes (asgn r) (seeds 21544) :=
  moveClause r 21544 (sparseMask 0x20502282f0c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6307 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := neg h (eq260 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21545 (r : Model) : Yes (asgn r) (seeds 21545) :=
  moveClause r 21545 (sparseMask 0x2f0b2f0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6308 r) rfl
  let h1 := neg h (eq6307 r) rfl
  h0.1 h1

theorem seed21546 (r : Model) : Yes (asgn r) (seeds 21546) :=
  moveClause r 21546 (sparseMask 0x2f092f0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6308 r) rfl
  let h1 := neg h (eq6306 r) rfl
  h0.2 h1

theorem seed21547 (r : Model) : Yes (asgn r) (seeds 21547) :=
  moveClause r 21547 (sparseMask 0x2f0a2f0c2f0e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6308 r) rfl
  let h1 := pos h (eq6307 r) rfl
  let h2 := pos h (eq6306 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21549 (r : Model) : Yes (asgn r) (seeds 21549) :=
  moveClause r 21549 (sparseMask 0x45f2f0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6309 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed21550 (r : Model) : Yes (asgn r) (seeds 21550) :=
  moveClause r 21550 (sparseMask 0x3582f0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6309 r) rfl
  let h1 := pos h (eq429 r) rfl
  h1 h0.2

theorem seed21551 (r : Model) : Yes (asgn r) (seeds 21551) :=
  moveClause r 21551 (sparseMask 0x35704602f10) (by decide +kernel) fun h =>
  let h0 := pos h (eq6309 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := neg h (eq429 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21552 (r : Model) : Yes (asgn r) (seeds 21552) :=
  moveClause r 21552 (sparseMask 0x2f0f2f11) (by decide +kernel) fun h =>
  let h0 := neg h (eq6310 r) rfl
  let h1 := neg h (eq6309 r) rfl
  h0.1 h1

theorem seed21553 (r : Model) : Yes (asgn r) (seeds 21553) :=
  moveClause r 21553 (sparseMask 0x2f0e2f11) (by decide +kernel) fun h =>
  let h0 := neg h (eq6310 r) rfl
  let h1 := pos h (eq6308 r) rfl
  h1 h0.2

theorem seed21554 (r : Model) : Yes (asgn r) (seeds 21554) :=
  moveClause r 21554 (sparseMask 0x2f0d2f102f12) (by decide +kernel) fun h =>
  let h0 := pos h (eq6310 r) rfl
  let h1 := pos h (eq6309 r) rfl
  let h2 := neg h (eq6308 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21556 (r : Model) : Yes (asgn r) (seeds 21556) :=
  moveClause r 21556 (sparseMask 0x8b2f13) (by decide +kernel) fun h =>
  let h0 := neg h (eq6311 r) rfl
  let h1 := neg h (eq71 r) rfl
  h0.1 h1

theorem seed21557 (r : Model) : Yes (asgn r) (seeds 21557) :=
  moveClause r 21557 (sparseMask 0xc62f13) (by decide +kernel) fun h =>
  let h0 := neg h (eq6311 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2

theorem seed21558 (r : Model) : Yes (asgn r) (seeds 21558) :=
  moveClause r 21558 (sparseMask 0x8c00c52f14) (by decide +kernel) fun h =>
  let h0 := pos h (eq6311 r) rfl
  let h1 := pos h (eq71 r) rfl
  let h2 := neg h (eq100 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21559 (r : Model) : Yes (asgn r) (seeds 21559) :=
  moveClause r 21559 (sparseMask 0x2f132f15) (by decide +kernel) fun h =>
  let h0 := neg h (eq6312 r) rfl
  let h1 := neg h (eq6311 r) rfl
  h0.1 h1

theorem seed21560 (r : Model) : Yes (asgn r) (seeds 21560) :=
  moveClause r 21560 (sparseMask 0x2f122f15) (by decide +kernel) fun h =>
  let h0 := neg h (eq6312 r) rfl
  let h1 := pos h (eq6310 r) rfl
  h1 h0.2

theorem seed21561 (r : Model) : Yes (asgn r) (seeds 21561) :=
  moveClause r 21561 (sparseMask 0x2f112f142f16) (by decide +kernel) fun h =>
  let h0 := pos h (eq6312 r) rfl
  let h1 := pos h (eq6311 r) rfl
  let h2 := neg h (eq6310 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21563 (r : Model) : Yes (asgn r) (seeds 21563) :=
  moveClause r 21563 (sparseMask 0x8f2f17) (by decide +kernel) fun h =>
  let h0 := neg h (eq6313 r) rfl
  let h1 := neg h (eq73 r) rfl
  h0.1 h1

theorem seed21564 (r : Model) : Yes (asgn r) (seeds 21564) :=
  moveClause r 21564 (sparseMask 0xca2f17) (by decide +kernel) fun h =>
  let h0 := neg h (eq6313 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2

theorem seed21565 (r : Model) : Yes (asgn r) (seeds 21565) :=
  moveClause r 21565 (sparseMask 0x9000c92f18) (by decide +kernel) fun h =>
  let h0 := pos h (eq6313 r) rfl
  let h1 := pos h (eq73 r) rfl
  let h2 := neg h (eq102 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21566 (r : Model) : Yes (asgn r) (seeds 21566) :=
  moveClause r 21566 (sparseMask 0x2f172f19) (by decide +kernel) fun h =>
  let h0 := neg h (eq6314 r) rfl
  let h1 := neg h (eq6313 r) rfl
  h0.1 h1

theorem seed21567 (r : Model) : Yes (asgn r) (seeds 21567) :=
  moveClause r 21567 (sparseMask 0x2f162f19) (by decide +kernel) fun h =>
  let h0 := neg h (eq6314 r) rfl
  let h1 := pos h (eq6312 r) rfl
  h1 h0.2

theorem seed21568 (r : Model) : Yes (asgn r) (seeds 21568) :=
  moveClause r 21568 (sparseMask 0x2f152f182f1a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6314 r) rfl
  let h1 := pos h (eq6313 r) rfl
  let h2 := neg h (eq6312 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21570 (r : Model) : Yes (asgn r) (seeds 21570) :=
  moveClause r 21570 (sparseMask 0x932f1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6315 r) rfl
  let h1 := neg h (eq75 r) rfl
  h0.1 h1

theorem seed21571 (r : Model) : Yes (asgn r) (seeds 21571) :=
  moveClause r 21571 (sparseMask 0xce2f1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6315 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2

theorem seed21572 (r : Model) : Yes (asgn r) (seeds 21572) :=
  moveClause r 21572 (sparseMask 0x9400cd2f1c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6315 r) rfl
  let h1 := pos h (eq75 r) rfl
  let h2 := neg h (eq104 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21573 (r : Model) : Yes (asgn r) (seeds 21573) :=
  moveClause r 21573 (sparseMask 0x2f1b2f1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6316 r) rfl
  let h1 := neg h (eq6315 r) rfl
  h0.1 h1

theorem seed21574 (r : Model) : Yes (asgn r) (seeds 21574) :=
  moveClause r 21574 (sparseMask 0x2f1a2f1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6316 r) rfl
  let h1 := pos h (eq6314 r) rfl
  h1 h0.2

theorem seed21575 (r : Model) : Yes (asgn r) (seeds 21575) :=
  moveClause r 21575 (sparseMask 0x2f192f1c2f1e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6316 r) rfl
  let h1 := pos h (eq6315 r) rfl
  let h2 := neg h (eq6314 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21577 (r : Model) : Yes (asgn r) (seeds 21577) :=
  moveClause r 21577 (sparseMask 0x972f1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6317 r) rfl
  let h1 := neg h (eq77 r) rfl
  h0.1 h1

theorem seed21578 (r : Model) : Yes (asgn r) (seeds 21578) :=
  moveClause r 21578 (sparseMask 0xd22f1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6317 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2

theorem seed21579 (r : Model) : Yes (asgn r) (seeds 21579) :=
  moveClause r 21579 (sparseMask 0x9800d12f20) (by decide +kernel) fun h =>
  let h0 := pos h (eq6317 r) rfl
  let h1 := pos h (eq77 r) rfl
  let h2 := neg h (eq106 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21580 (r : Model) : Yes (asgn r) (seeds 21580) :=
  moveClause r 21580 (sparseMask 0x2f1f2f21) (by decide +kernel) fun h =>
  let h0 := neg h (eq6318 r) rfl
  let h1 := neg h (eq6317 r) rfl
  h0.1 h1

theorem seed21581 (r : Model) : Yes (asgn r) (seeds 21581) :=
  moveClause r 21581 (sparseMask 0x2f1e2f21) (by decide +kernel) fun h =>
  let h0 := neg h (eq6318 r) rfl
  let h1 := pos h (eq6316 r) rfl
  h1 h0.2

theorem seed21582 (r : Model) : Yes (asgn r) (seeds 21582) :=
  moveClause r 21582 (sparseMask 0x2f1d2f202f22) (by decide +kernel) fun h =>
  let h0 := pos h (eq6318 r) rfl
  let h1 := pos h (eq6317 r) rfl
  let h2 := neg h (eq6316 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21584 (r : Model) : Yes (asgn r) (seeds 21584) :=
  moveClause r 21584 (sparseMask 0x9b2f23) (by decide +kernel) fun h =>
  let h0 := neg h (eq6319 r) rfl
  let h1 := neg h (eq79 r) rfl
  h0.1 h1

theorem seed21585 (r : Model) : Yes (asgn r) (seeds 21585) :=
  moveClause r 21585 (sparseMask 0xd62f23) (by decide +kernel) fun h =>
  let h0 := neg h (eq6319 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2

theorem seed21586 (r : Model) : Yes (asgn r) (seeds 21586) :=
  moveClause r 21586 (sparseMask 0x9c00d52f24) (by decide +kernel) fun h =>
  let h0 := pos h (eq6319 r) rfl
  let h1 := pos h (eq79 r) rfl
  let h2 := neg h (eq108 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21587 (r : Model) : Yes (asgn r) (seeds 21587) :=
  moveClause r 21587 (sparseMask 0x2f232f25) (by decide +kernel) fun h =>
  let h0 := neg h (eq6320 r) rfl
  let h1 := neg h (eq6319 r) rfl
  h0.1 h1

theorem seed21588 (r : Model) : Yes (asgn r) (seeds 21588) :=
  moveClause r 21588 (sparseMask 0x2f222f25) (by decide +kernel) fun h =>
  let h0 := neg h (eq6320 r) rfl
  let h1 := pos h (eq6318 r) rfl
  h1 h0.2

theorem seed21589 (r : Model) : Yes (asgn r) (seeds 21589) :=
  moveClause r 21589 (sparseMask 0x2f212f242f26) (by decide +kernel) fun h =>
  let h0 := pos h (eq6320 r) rfl
  let h1 := pos h (eq6319 r) rfl
  let h2 := neg h (eq6318 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21591 (r : Model) : Yes (asgn r) (seeds 21591) :=
  moveClause r 21591 (sparseMask 0x9f2f27) (by decide +kernel) fun h =>
  let h0 := neg h (eq6321 r) rfl
  let h1 := neg h (eq81 r) rfl
  h0.1 h1

theorem seed21592 (r : Model) : Yes (asgn r) (seeds 21592) :=
  moveClause r 21592 (sparseMask 0xda2f27) (by decide +kernel) fun h =>
  let h0 := neg h (eq6321 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2

theorem seed21593 (r : Model) : Yes (asgn r) (seeds 21593) :=
  moveClause r 21593 (sparseMask 0xa000d92f28) (by decide +kernel) fun h =>
  let h0 := pos h (eq6321 r) rfl
  let h1 := pos h (eq81 r) rfl
  let h2 := neg h (eq110 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21594 (r : Model) : Yes (asgn r) (seeds 21594) :=
  moveClause r 21594 (sparseMask 0x2f262f29) (by decide +kernel) fun h =>
  let h0 := neg h (eq6322 r) rfl
  let h1 := pos h (eq6320 r) rfl
  h1 h0.2

theorem seed21595 (r : Model) : Yes (asgn r) (seeds 21595) :=
  moveClause r 21595 (sparseMask 0x2f252f282f2a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6322 r) rfl
  let h1 := pos h (eq6321 r) rfl
  let h2 := neg h (eq6320 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21597 (r : Model) : Yes (asgn r) (seeds 21597) :=
  moveClause r 21597 (sparseMask 0xab2f2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6323 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed21598 (r : Model) : Yes (asgn r) (seeds 21598) :=
  moveClause r 21598 (sparseMask 0x722f2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6323 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2

theorem seed21599 (r : Model) : Yes (asgn r) (seeds 21599) :=
  moveClause r 21599 (sparseMask 0x7100ac2f2c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6323 r) rfl
  let h1 := pos h (eq87 r) rfl
  let h2 := neg h (eq58 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
