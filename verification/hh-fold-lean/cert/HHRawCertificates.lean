import HHRawFold
import HHRaw0
import HHRaw4
import HHRaw8
import HHRaw12
import HHRaw16
import HHRaw20
import HHRaw24
import HHRaw28
import HHRaw32
import HHRaw36
import HHRaw40
import HHRaw44
import HHRaw48
import HHRaw52
import HHRaw56
import HHRaw60
import HHRaw64
import HHRaw68
import HHRaw72
import HHRaw76
import HHRaw80
import HHRaw84
import HHRaw88
import HHRaw92
import HHRaw96
import HHRaw100
import HHRaw104
import HHRaw108
import HHRaw112
import HHRaw116
import HHRaw120
import HHRaw124
import HHRaw128
import HHRaw132
import HHRaw136
import HHRaw140
import HHRaw144
import HHRaw148
import HHRaw152
import HHRaw156
import HHRaw160
import HHRaw164
import HHRaw168
import HHRaw172
import HHRaw176
import HHRaw180
import HHRaw184
import HHRaw188
import HHRaw192
import HHRaw196
import HHRaw200
import HHRaw204
import HHRaw208
import HHRaw212
import HHRaw216
import HHRaw220
import HHRaw224
import HHRaw228
import HHRaw232
import HHRaw236
import HHRaw240
import HHRaw244
import HHRaw248
import HHRaw252
import HHRaw256
import HHRaw260
import HHRaw264
import HHRaw268
import HHRaw272
import HHRaw276
import HHRaw280
import HHRaw284
import HHRaw288
import HHRaw292
import HHRaw296
import HHRaw300
import HHRaw304
import HHRaw308
import HHRaw312
import HHRaw316
import HHRaw320
import HHRaw324
import HHRaw328
import HHRaw332
import HHRaw336
import HHRaw340
import HHRaw344
import HHRaw348
import HHRaw352
import HHRaw356
import HHRaw360
import HHRaw364
import HHRaw368
import HHRaw372
import HHRaw376
import HHRaw380

/-! Combining the row witnesses without recomputing their products. -/
namespace HHRaw

def Block (base count : Nat) : Prop :=
  ∀ j : Nat, j < count → ∃ r : Nat, pass (base + j) r = true

private theorem single {i r : Nat} (h : pass i r = true) : Block i 1 := by
  intro j hj
  have hz : j = 0 := by omega
  exact ⟨r,by simpa only [hz,Nat.add_zero] using h⟩

private theorem join {i n m : Nat} (a : Block i n) (b : Block (i+n) m) :
    Block i (n+m) := by
  intro j hj
  by_cases hn : j < n
  · exact a j hn
  · have h := b (j-n) (by omega)
    rw [show i+n+(j-n) = i+j by omega] at h
    exact h

private theorem part0 : Block 0 32 :=
  (join (join (join (join (join (single p0) (single p1)) (join (single p2) (single p3))) (join (join (single p4) (single p5)) (join (single p6) (single p7)))) (join (join (join (single p8) (single p9)) (join (single p10) (single p11))) (join (join (single p12) (single p13)) (join (single p14) (single p15))))) (join (join (join (join (single p16) (single p17)) (join (single p18) (single p19))) (join (join (single p20) (single p21)) (join (single p22) (single p23)))) (join (join (join (single p24) (single p25)) (join (single p26) (single p27))) (join (join (single p28) (single p29)) (join (single p30) (single p31))))))
private theorem part32 : Block 32 32 :=
  (join (join (join (join (join (single p32) (single p33)) (join (single p34) (single p35))) (join (join (single p36) (single p37)) (join (single p38) (single p39)))) (join (join (join (single p40) (single p41)) (join (single p42) (single p43))) (join (join (single p44) (single p45)) (join (single p46) (single p47))))) (join (join (join (join (single p48) (single p49)) (join (single p50) (single p51))) (join (join (single p52) (single p53)) (join (single p54) (single p55)))) (join (join (join (single p56) (single p57)) (join (single p58) (single p59))) (join (join (single p60) (single p61)) (join (single p62) (single p63))))))
private theorem part64 : Block 64 32 :=
  (join (join (join (join (join (single p64) (single p65)) (join (single p66) (single p67))) (join (join (single p68) (single p69)) (join (single p70) (single p71)))) (join (join (join (single p72) (single p73)) (join (single p74) (single p75))) (join (join (single p76) (single p77)) (join (single p78) (single p79))))) (join (join (join (join (single p80) (single p81)) (join (single p82) (single p83))) (join (join (single p84) (single p85)) (join (single p86) (single p87)))) (join (join (join (single p88) (single p89)) (join (single p90) (single p91))) (join (join (single p92) (single p93)) (join (single p94) (single p95))))))
private theorem part96 : Block 96 32 :=
  (join (join (join (join (join (single p96) (single p97)) (join (single p98) (single p99))) (join (join (single p100) (single p101)) (join (single p102) (single p103)))) (join (join (join (single p104) (single p105)) (join (single p106) (single p107))) (join (join (single p108) (single p109)) (join (single p110) (single p111))))) (join (join (join (join (single p112) (single p113)) (join (single p114) (single p115))) (join (join (single p116) (single p117)) (join (single p118) (single p119)))) (join (join (join (single p120) (single p121)) (join (single p122) (single p123))) (join (join (single p124) (single p125)) (join (single p126) (single p127))))))
private theorem part128 : Block 128 32 :=
  (join (join (join (join (join (single p128) (single p129)) (join (single p130) (single p131))) (join (join (single p132) (single p133)) (join (single p134) (single p135)))) (join (join (join (single p136) (single p137)) (join (single p138) (single p139))) (join (join (single p140) (single p141)) (join (single p142) (single p143))))) (join (join (join (join (single p144) (single p145)) (join (single p146) (single p147))) (join (join (single p148) (single p149)) (join (single p150) (single p151)))) (join (join (join (single p152) (single p153)) (join (single p154) (single p155))) (join (join (single p156) (single p157)) (join (single p158) (single p159))))))
private theorem part160 : Block 160 32 :=
  (join (join (join (join (join (single p160) (single p161)) (join (single p162) (single p163))) (join (join (single p164) (single p165)) (join (single p166) (single p167)))) (join (join (join (single p168) (single p169)) (join (single p170) (single p171))) (join (join (single p172) (single p173)) (join (single p174) (single p175))))) (join (join (join (join (single p176) (single p177)) (join (single p178) (single p179))) (join (join (single p180) (single p181)) (join (single p182) (single p183)))) (join (join (join (single p184) (single p185)) (join (single p186) (single p187))) (join (join (single p188) (single p189)) (join (single p190) (single p191))))))
private theorem part192 : Block 192 32 :=
  (join (join (join (join (join (single p192) (single p193)) (join (single p194) (single p195))) (join (join (single p196) (single p197)) (join (single p198) (single p199)))) (join (join (join (single p200) (single p201)) (join (single p202) (single p203))) (join (join (single p204) (single p205)) (join (single p206) (single p207))))) (join (join (join (join (single p208) (single p209)) (join (single p210) (single p211))) (join (join (single p212) (single p213)) (join (single p214) (single p215)))) (join (join (join (single p216) (single p217)) (join (single p218) (single p219))) (join (join (single p220) (single p221)) (join (single p222) (single p223))))))
private theorem part224 : Block 224 32 :=
  (join (join (join (join (join (single p224) (single p225)) (join (single p226) (single p227))) (join (join (single p228) (single p229)) (join (single p230) (single p231)))) (join (join (join (single p232) (single p233)) (join (single p234) (single p235))) (join (join (single p236) (single p237)) (join (single p238) (single p239))))) (join (join (join (join (single p240) (single p241)) (join (single p242) (single p243))) (join (join (single p244) (single p245)) (join (single p246) (single p247)))) (join (join (join (single p248) (single p249)) (join (single p250) (single p251))) (join (join (single p252) (single p253)) (join (single p254) (single p255))))))
private theorem part256 : Block 256 32 :=
  (join (join (join (join (join (single p256) (single p257)) (join (single p258) (single p259))) (join (join (single p260) (single p261)) (join (single p262) (single p263)))) (join (join (join (single p264) (single p265)) (join (single p266) (single p267))) (join (join (single p268) (single p269)) (join (single p270) (single p271))))) (join (join (join (join (single p272) (single p273)) (join (single p274) (single p275))) (join (join (single p276) (single p277)) (join (single p278) (single p279)))) (join (join (join (single p280) (single p281)) (join (single p282) (single p283))) (join (join (single p284) (single p285)) (join (single p286) (single p287))))))
private theorem part288 : Block 288 32 :=
  (join (join (join (join (join (single p288) (single p289)) (join (single p290) (single p291))) (join (join (single p292) (single p293)) (join (single p294) (single p295)))) (join (join (join (single p296) (single p297)) (join (single p298) (single p299))) (join (join (single p300) (single p301)) (join (single p302) (single p303))))) (join (join (join (join (single p304) (single p305)) (join (single p306) (single p307))) (join (join (single p308) (single p309)) (join (single p310) (single p311)))) (join (join (join (single p312) (single p313)) (join (single p314) (single p315))) (join (join (single p316) (single p317)) (join (single p318) (single p319))))))
private theorem part320 : Block 320 32 :=
  (join (join (join (join (join (single p320) (single p321)) (join (single p322) (single p323))) (join (join (single p324) (single p325)) (join (single p326) (single p327)))) (join (join (join (single p328) (single p329)) (join (single p330) (single p331))) (join (join (single p332) (single p333)) (join (single p334) (single p335))))) (join (join (join (join (single p336) (single p337)) (join (single p338) (single p339))) (join (join (single p340) (single p341)) (join (single p342) (single p343)))) (join (join (join (single p344) (single p345)) (join (single p346) (single p347))) (join (join (single p348) (single p349)) (join (single p350) (single p351))))))
private theorem part352 : Block 352 31 :=
  (join (join (join (join (single p352) (join (single p353) (single p354))) (join (join (single p355) (single p356)) (join (single p357) (single p358)))) (join (join (join (single p359) (single p360)) (join (single p361) (single p362))) (join (join (single p363) (single p364)) (join (single p365) (single p366))))) (join (join (join (join (single p367) (single p368)) (join (single p369) (single p370))) (join (join (single p371) (single p372)) (join (single p373) (single p374)))) (join (join (join (single p375) (single p376)) (join (single p377) (single p378))) (join (join (single p379) (single p380)) (join (single p381) (single p382))))))

theorem proved : Block 0 383 :=
  (join (join (join (join (join (join (join (join (join (join (join part0 part32) part64) part96) part128) part160) part192) part224) part256) part288) part320) part352)

/-- The only remaining input concerns the original flow, its jets and its
domain. No preconditioner, norm estimate or root witness is required. -/
theorem fold_from_raw {A : HHShooting.Arcs} (h : RawBounds A) : HHFold.Target := by
  have all : ∀ i : HHBound.I, ∃ r : Nat, pass i.val r = true := by
    intro i
    simpa only [Nat.zero_add] using proved i.val i.isLt
  exact raw_fold h (fun i ↦ Classical.choose (all i)) (fun i ↦ Classical.choose_spec (all i))

#print axioms HHRaw.fold_from_raw
end HHRaw
