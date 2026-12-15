import FastTable
namespace ElevenFiveSAT
open Resolution
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def compareSeeds (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => @Bool.rec (fun _ => Bool) false (compareSeeds (start+1) n)
      (Nat.beq (fastSeed start) (sdb start))

theorem seedBlock (start count : Nat) (h : compareSeeds start count = true) :
    ∀ i, start ≤ i → i < start+count → fastSeed i = sdb i := by
  induction count generalizing start with
  | zero => intro i lo hi; omega
  | succ n ih =>
    rw [compareSeeds] at h
    cases eq : Nat.beq (fastSeed start) (sdb start) with
    | false => rw [eq] at h; contradiction
    | true =>
      rw [eq] at h
      intro i lo hi
      by_cases same : i = start
      · subst i
        exact Nat.eq_of_beq_eq_true eq
      · exact ih (start+1) h i (by omega) (by omega)

def EqualOn (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → fastSeed i = sdb i
theorem fuseSeeds {lo mid hi : Nat} (u : EqualOn lo mid) (v : EqualOn mid hi) :
    EqualOn lo hi := by
  intro i a b
  by_cases h : i < mid
  · exact u _ a h
  · exact v _ (Nat.le_of_not_gt h) b

private theorem e0 : EqualOn 0 256 := seedBlock 0 256 (by decide +kernel)
private theorem e256 : EqualOn 256 512 := seedBlock 256 256 (by decide +kernel)
private theorem e512 : EqualOn 512 768 := seedBlock 512 256 (by decide +kernel)
private theorem e768 : EqualOn 768 1024 := seedBlock 768 256 (by decide +kernel)
private theorem e1024 : EqualOn 1024 1280 := seedBlock 1024 256 (by decide +kernel)
private theorem e1280 : EqualOn 1280 1536 := seedBlock 1280 256 (by decide +kernel)
private theorem e1536 : EqualOn 1536 1792 := seedBlock 1536 256 (by decide +kernel)
private theorem e1792 : EqualOn 1792 2048 := seedBlock 1792 256 (by decide +kernel)
private theorem e2048 : EqualOn 2048 2304 := seedBlock 2048 256 (by decide +kernel)
private theorem e2304 : EqualOn 2304 2560 := seedBlock 2304 256 (by decide +kernel)
private theorem e2560 : EqualOn 2560 2816 := seedBlock 2560 256 (by decide +kernel)
private theorem e2816 : EqualOn 2816 3072 := seedBlock 2816 256 (by decide +kernel)
private theorem e3072 : EqualOn 3072 3328 := seedBlock 3072 256 (by decide +kernel)
private theorem e3328 : EqualOn 3328 3584 := seedBlock 3328 256 (by decide +kernel)
private theorem e3584 : EqualOn 3584 3840 := seedBlock 3584 256 (by decide +kernel)
private theorem e3840 : EqualOn 3840 4096 := seedBlock 3840 256 (by decide +kernel)
private theorem e4096 : EqualOn 4096 4352 := seedBlock 4096 256 (by decide +kernel)
private theorem e4352 : EqualOn 4352 4608 := seedBlock 4352 256 (by decide +kernel)
private theorem e4608 : EqualOn 4608 4864 := seedBlock 4608 256 (by decide +kernel)
private theorem e4864 : EqualOn 4864 5120 := seedBlock 4864 256 (by decide +kernel)
private theorem e5120 : EqualOn 5120 5376 := seedBlock 5120 256 (by decide +kernel)
private theorem e5376 : EqualOn 5376 5632 := seedBlock 5376 256 (by decide +kernel)
private theorem e5632 : EqualOn 5632 5888 := seedBlock 5632 256 (by decide +kernel)
private theorem e5888 : EqualOn 5888 6144 := seedBlock 5888 256 (by decide +kernel)
private theorem e6144 : EqualOn 6144 6400 := seedBlock 6144 256 (by decide +kernel)
private theorem e6400 : EqualOn 6400 6656 := seedBlock 6400 256 (by decide +kernel)
private theorem e6656 : EqualOn 6656 6912 := seedBlock 6656 256 (by decide +kernel)
private theorem e6912 : EqualOn 6912 7168 := seedBlock 6912 256 (by decide +kernel)
private theorem e7168 : EqualOn 7168 7424 := seedBlock 7168 256 (by decide +kernel)
private theorem e7424 : EqualOn 7424 7680 := seedBlock 7424 256 (by decide +kernel)
private theorem e7680 : EqualOn 7680 7936 := seedBlock 7680 256 (by decide +kernel)
private theorem e7936 : EqualOn 7936 8192 := seedBlock 7936 256 (by decide +kernel)
private theorem e8192 : EqualOn 8192 8448 := seedBlock 8192 256 (by decide +kernel)
private theorem e8448 : EqualOn 8448 8704 := seedBlock 8448 256 (by decide +kernel)
private theorem e8704 : EqualOn 8704 8960 := seedBlock 8704 256 (by decide +kernel)
private theorem e8960 : EqualOn 8960 9216 := seedBlock 8960 256 (by decide +kernel)
private theorem e9216 : EqualOn 9216 9472 := seedBlock 9216 256 (by decide +kernel)
private theorem e9472 : EqualOn 9472 9728 := seedBlock 9472 256 (by decide +kernel)
private theorem e9728 : EqualOn 9728 9984 := seedBlock 9728 256 (by decide +kernel)
private theorem e9984 : EqualOn 9984 10240 := seedBlock 9984 256 (by decide +kernel)
private theorem e10240 : EqualOn 10240 10496 := seedBlock 10240 256 (by decide +kernel)
private theorem e10496 : EqualOn 10496 10752 := seedBlock 10496 256 (by decide +kernel)
private theorem e10752 : EqualOn 10752 11008 := seedBlock 10752 256 (by decide +kernel)
private theorem e11008 : EqualOn 11008 11264 := seedBlock 11008 256 (by decide +kernel)
private theorem e11264 : EqualOn 11264 11520 := seedBlock 11264 256 (by decide +kernel)
private theorem e11520 : EqualOn 11520 11776 := seedBlock 11520 256 (by decide +kernel)
private theorem e11776 : EqualOn 11776 12032 := seedBlock 11776 256 (by decide +kernel)
private theorem e12032 : EqualOn 12032 12288 := seedBlock 12032 256 (by decide +kernel)
private theorem e12288 : EqualOn 12288 12544 := seedBlock 12288 256 (by decide +kernel)
private theorem e12544 : EqualOn 12544 12800 := seedBlock 12544 256 (by decide +kernel)
private theorem e12800 : EqualOn 12800 13056 := seedBlock 12800 256 (by decide +kernel)
private theorem e13056 : EqualOn 13056 13312 := seedBlock 13056 256 (by decide +kernel)
private theorem e13312 : EqualOn 13312 13568 := seedBlock 13312 256 (by decide +kernel)
private theorem e13568 : EqualOn 13568 13824 := seedBlock 13568 256 (by decide +kernel)
private theorem e13824 : EqualOn 13824 14080 := seedBlock 13824 256 (by decide +kernel)
private theorem e14080 : EqualOn 14080 14336 := seedBlock 14080 256 (by decide +kernel)
private theorem e14336 : EqualOn 14336 14592 := seedBlock 14336 256 (by decide +kernel)
private theorem e14592 : EqualOn 14592 14848 := seedBlock 14592 256 (by decide +kernel)
private theorem e14848 : EqualOn 14848 15104 := seedBlock 14848 256 (by decide +kernel)
private theorem e15104 : EqualOn 15104 15360 := seedBlock 15104 256 (by decide +kernel)
private theorem e15360 : EqualOn 15360 15616 := seedBlock 15360 256 (by decide +kernel)
private theorem e15616 : EqualOn 15616 15872 := seedBlock 15616 256 (by decide +kernel)
private theorem e15872 : EqualOn 15872 16128 := seedBlock 15872 256 (by decide +kernel)
private theorem e16128 : EqualOn 16128 16384 := seedBlock 16128 256 (by decide +kernel)
private theorem e16384 : EqualOn 16384 16640 := seedBlock 16384 256 (by decide +kernel)
private theorem e16640 : EqualOn 16640 16896 := seedBlock 16640 256 (by decide +kernel)
private theorem e16896 : EqualOn 16896 17152 := seedBlock 16896 256 (by decide +kernel)
private theorem e17152 : EqualOn 17152 17408 := seedBlock 17152 256 (by decide +kernel)
private theorem e17408 : EqualOn 17408 17664 := seedBlock 17408 256 (by decide +kernel)
private theorem e17664 : EqualOn 17664 17920 := seedBlock 17664 256 (by decide +kernel)
private theorem e17920 : EqualOn 17920 18176 := seedBlock 17920 256 (by decide +kernel)
private theorem e18176 : EqualOn 18176 18432 := seedBlock 18176 256 (by decide +kernel)
private theorem e18432 : EqualOn 18432 18688 := seedBlock 18432 256 (by decide +kernel)
private theorem e18688 : EqualOn 18688 18944 := seedBlock 18688 256 (by decide +kernel)
private theorem e18944 : EqualOn 18944 19200 := seedBlock 18944 256 (by decide +kernel)
private theorem e19200 : EqualOn 19200 19456 := seedBlock 19200 256 (by decide +kernel)
private theorem e19456 : EqualOn 19456 19712 := seedBlock 19456 256 (by decide +kernel)
private theorem e19712 : EqualOn 19712 19968 := seedBlock 19712 256 (by decide +kernel)
private theorem e19968 : EqualOn 19968 20224 := seedBlock 19968 256 (by decide +kernel)
private theorem e20224 : EqualOn 20224 20480 := seedBlock 20224 256 (by decide +kernel)
private theorem e20480 : EqualOn 20480 20736 := seedBlock 20480 256 (by decide +kernel)
private theorem e20736 : EqualOn 20736 20992 := seedBlock 20736 256 (by decide +kernel)
private theorem e20992 : EqualOn 20992 21248 := seedBlock 20992 256 (by decide +kernel)
private theorem e21248 : EqualOn 21248 21504 := seedBlock 21248 256 (by decide +kernel)
private theorem e21504 : EqualOn 21504 21760 := seedBlock 21504 256 (by decide +kernel)
private theorem e21760 : EqualOn 21760 22016 := seedBlock 21760 256 (by decide +kernel)
private theorem e22016 : EqualOn 22016 22272 := seedBlock 22016 256 (by decide +kernel)
private theorem e22272 : EqualOn 22272 22528 := seedBlock 22272 256 (by decide +kernel)
private theorem e22528 : EqualOn 22528 22784 := seedBlock 22528 256 (by decide +kernel)
private theorem e22784 : EqualOn 22784 23040 := seedBlock 22784 256 (by decide +kernel)
private theorem e23040 : EqualOn 23040 23296 := seedBlock 23040 256 (by decide +kernel)
private theorem e23296 : EqualOn 23296 23552 := seedBlock 23296 256 (by decide +kernel)
private theorem e23552 : EqualOn 23552 23808 := seedBlock 23552 256 (by decide +kernel)
private theorem e23808 : EqualOn 23808 24064 := seedBlock 23808 256 (by decide +kernel)
private theorem e24064 : EqualOn 24064 24320 := seedBlock 24064 256 (by decide +kernel)
private theorem e24320 : EqualOn 24320 24576 := seedBlock 24320 256 (by decide +kernel)
private theorem e24576 : EqualOn 24576 24832 := seedBlock 24576 256 (by decide +kernel)
private theorem e24832 : EqualOn 24832 25088 := seedBlock 24832 256 (by decide +kernel)
private theorem e25088 : EqualOn 25088 25344 := seedBlock 25088 256 (by decide +kernel)
private theorem e25344 : EqualOn 25344 25600 := seedBlock 25344 256 (by decide +kernel)
private theorem e25600 : EqualOn 25600 25856 := seedBlock 25600 256 (by decide +kernel)
private theorem e25856 : EqualOn 25856 26112 := seedBlock 25856 256 (by decide +kernel)
private theorem e26112 : EqualOn 26112 26368 := seedBlock 26112 256 (by decide +kernel)
private theorem e26368 : EqualOn 26368 26624 := seedBlock 26368 256 (by decide +kernel)
private theorem e26624 : EqualOn 26624 26880 := seedBlock 26624 256 (by decide +kernel)
private theorem e26880 : EqualOn 26880 27136 := seedBlock 26880 256 (by decide +kernel)
private theorem e27136 : EqualOn 27136 27392 := seedBlock 27136 256 (by decide +kernel)
private theorem e27392 : EqualOn 27392 27648 := seedBlock 27392 256 (by decide +kernel)
private theorem e27648 : EqualOn 27648 27904 := seedBlock 27648 256 (by decide +kernel)
private theorem e27904 : EqualOn 27904 28160 := seedBlock 27904 256 (by decide +kernel)
private theorem e28160 : EqualOn 28160 28416 := seedBlock 28160 256 (by decide +kernel)
private theorem e28416 : EqualOn 28416 28672 := seedBlock 28416 256 (by decide +kernel)
private theorem e28672 : EqualOn 28672 28928 := seedBlock 28672 256 (by decide +kernel)
private theorem e28928 : EqualOn 28928 29184 := seedBlock 28928 256 (by decide +kernel)
private theorem e29184 : EqualOn 29184 29440 := seedBlock 29184 256 (by decide +kernel)
private theorem e29440 : EqualOn 29440 29696 := seedBlock 29440 256 (by decide +kernel)
private theorem e29696 : EqualOn 29696 29952 := seedBlock 29696 256 (by decide +kernel)
private theorem e29952 : EqualOn 29952 30202 := seedBlock 29952 250 (by decide +kernel)
private theorem allEqual : EqualOn 0 30202 := (fuseSeeds (fuseSeeds (fuseSeeds (fuseSeeds (fuseSeeds (fuseSeeds e0 (fuseSeeds e256 e512)) (fuseSeeds (fuseSeeds e768 e1024) (fuseSeeds e1280 e1536))) (fuseSeeds (fuseSeeds e1792 (fuseSeeds e2048 e2304)) (fuseSeeds (fuseSeeds e2560 e2816) (fuseSeeds e3072 e3328)))) (fuseSeeds (fuseSeeds (fuseSeeds e3584 (fuseSeeds e3840 e4096)) (fuseSeeds (fuseSeeds e4352 e4608) (fuseSeeds e4864 e5120))) (fuseSeeds (fuseSeeds (fuseSeeds e5376 e5632) (fuseSeeds e5888 e6144)) (fuseSeeds (fuseSeeds e6400 e6656) (fuseSeeds e6912 e7168))))) (fuseSeeds (fuseSeeds (fuseSeeds (fuseSeeds e7424 (fuseSeeds e7680 e7936)) (fuseSeeds (fuseSeeds e8192 e8448) (fuseSeeds e8704 e8960))) (fuseSeeds (fuseSeeds (fuseSeeds e9216 e9472) (fuseSeeds e9728 e9984)) (fuseSeeds (fuseSeeds e10240 e10496) (fuseSeeds e10752 e11008)))) (fuseSeeds (fuseSeeds (fuseSeeds e11264 (fuseSeeds e11520 e11776)) (fuseSeeds (fuseSeeds e12032 e12288) (fuseSeeds e12544 e12800))) (fuseSeeds (fuseSeeds (fuseSeeds e13056 e13312) (fuseSeeds e13568 e13824)) (fuseSeeds (fuseSeeds e14080 e14336) (fuseSeeds e14592 e14848)))))) (fuseSeeds (fuseSeeds (fuseSeeds (fuseSeeds (fuseSeeds e15104 (fuseSeeds e15360 e15616)) (fuseSeeds (fuseSeeds e15872 e16128) (fuseSeeds e16384 e16640))) (fuseSeeds (fuseSeeds e16896 (fuseSeeds e17152 e17408)) (fuseSeeds (fuseSeeds e17664 e17920) (fuseSeeds e18176 e18432)))) (fuseSeeds (fuseSeeds (fuseSeeds e18688 (fuseSeeds e18944 e19200)) (fuseSeeds (fuseSeeds e19456 e19712) (fuseSeeds e19968 e20224))) (fuseSeeds (fuseSeeds (fuseSeeds e20480 e20736) (fuseSeeds e20992 e21248)) (fuseSeeds (fuseSeeds e21504 e21760) (fuseSeeds e22016 e22272))))) (fuseSeeds (fuseSeeds (fuseSeeds (fuseSeeds e22528 (fuseSeeds e22784 e23040)) (fuseSeeds (fuseSeeds e23296 e23552) (fuseSeeds e23808 e24064))) (fuseSeeds (fuseSeeds (fuseSeeds e24320 e24576) (fuseSeeds e24832 e25088)) (fuseSeeds (fuseSeeds e25344 e25600) (fuseSeeds e25856 e26112)))) (fuseSeeds (fuseSeeds (fuseSeeds e26368 (fuseSeeds e26624 e26880)) (fuseSeeds (fuseSeeds e27136 e27392) (fuseSeeds e27648 e27904))) (fuseSeeds (fuseSeeds (fuseSeeds e28160 e28416) (fuseSeeds e28672 e28928)) (fuseSeeds (fuseSeeds e29184 e29440) (fuseSeeds e29696 e29952)))))))
theorem fastSeedEq (i : Nat) (hi : i < 30202) : fastSeed i = seeds i := by
  rw [seeds, if_pos hi]
  exact allEqual i (Nat.zero_le i) hi
end
end ElevenFiveSAT
#print axioms ElevenFiveSAT.fastSeedEq
