import CycleFour

namespace Eleven
open AndNetSaturation
variable {n m : Nat} {A G D : Rel n}

/-- 5-cycle with signs ----- in target order. -/
theorem fiveTest (s : Screen n m A G D) (i j k h a : Fin n)
    (ei : B G D a i)
    (ej : B G D i j)
    (ek : B G D j k)
    (eh : B G D k h)
    (ea : B G D h a)
    (ncij : ¬ Clash A G D i j a i)
    (ncik : ¬ Clash A G D i k a j)
    (ncih : ¬ Clash A G D i h a k)
    (ncia : ¬ Clash A G D i a a h)
    (ncji : ¬ Clash A G D j i i a)
    (ncjk : ¬ Clash A G D j k i j)
    (ncjh : ¬ Clash A G D j h i k)
    (ncja : ¬ Clash A G D j a i h)
    (ncki : ¬ Clash A G D k i j a)
    (nckj : ¬ Clash A G D k j j i)
    (nckh : ¬ Clash A G D k h j k)
    (ncka : ¬ Clash A G D k a j h)
    (nchi : ¬ Clash A G D h i k a)
    (nchj : ¬ Clash A G D h j k i)
    (nchk : ¬ Clash A G D h k k j)
    (ncha : ¬ Clash A G D h a k h)
    (ncai : ¬ Clash A G D a i h a)
    (ncaj : ¬ Clash A G D a j h i)
    (ncak : ¬ Clash A G D a k h j)
    (ncah : ¬ Clash A G D a h h k) : False := by
  classical
  let mark (t : Fin n) := (A t i ∧ t ≠ a) ∨ (A t j ∧ t ≠ i) ∨ (A t k ∧ t ≠ j) ∨ (A t h ∧ t ≠ k) ∨ (A t a ∧ t ≠ h)
  let v (t : Fin n) := decide (mark t)
  have self (x z : Fin n) : ¬ Clash A G D x x z z := by
    rintro ⟨t,_,_,a,b⟩
    exact s.gap t x a b.1
  have onCycle {x z : Fin n} {bit : Bool} (lit : rows A (B G D) z x bit)
      (yes : ∀ t, A t x → t ≠ z → mark t)
      (offi : ¬ Clash A G D i x a z)
      (offj : ¬ Clash A G D j x i z)
      (offk : ¬ Clash A G D k x j z)
      (offh : ¬ Clash A G D h x k z)
      (offa : ¬ Clash A G D a x h z) :
      Active (rows A (B G D)) v z x bit := by
    refine ⟨lit,?_⟩
    intro t c q ne
    cases c with
    | true => exact decide_eq_true (yes t q ne)
    | false =>
      apply decide_eq_false
      rintro (⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩)
      · exact offi ⟨t,u,ne,anc,q⟩
      · exact offj ⟨t,u,ne,anc,q⟩
      · exact offk ⟨t,u,ne,anc,q⟩
      · exact offh ⟨t,u,ne,anc,q⟩
      · exact offa ⟨t,u,ne,anc,q⟩
  have i' := onCycle (x:=i) (z:=a) (bit:=false) ei
    (fun _ anc ne => .inl ⟨anc,ne⟩) (self i a) ncji ncki nchi ncai
  have j' := onCycle (x:=j) (z:=i) (bit:=false) ej
    (fun _ anc ne => .inr (.inl ⟨anc,ne⟩)) ncij (self j i) nckj nchj ncaj
  have k' := onCycle (x:=k) (z:=j) (bit:=false) ek
    (fun _ anc ne => .inr (.inr (.inl ⟨anc,ne⟩))) ncik ncjk (self k j) nchk ncak
  have h' := onCycle (x:=h) (z:=k) (bit:=false) eh
    (fun _ anc ne => .inr (.inr (.inr (.inl ⟨anc,ne⟩)))) ncih ncjh nckh (self h k) ncah
  have a' := onCycle (x:=a) (z:=h) (bit:=false) ea
    (fun _ anc ne => .inr (.inr (.inr (.inr (⟨anc,ne⟩))))) ncia ncja ncka ncha (self a h)
  exact s.cycles v a ((((i'.single.snoc j').snoc k').snoc h').snoc a')

/-- 5-cycle with signs +-+-- in target order. -/
theorem fiveTestAlt (s : Screen n m A G D) (i j k h a : Fin n)
    (ei : A a i)
    (ej : B G D i j)
    (ek : A j k)
    (eh : B G D k h)
    (ea : B G D h a)
    (ncij : ¬ Clash A G D i j a i)
    (ncik : ¬ Clash A G D i k a j)
    (ncih : ¬ Clash A G D i h a k)
    (ncia : ¬ Clash A G D i a a h)
    (ncji : ¬ Clash A G D j i i a)
    (ncjk : ¬ Clash A G D j k i j)
    (ncjh : ¬ Clash A G D j h i k)
    (ncja : ¬ Clash A G D j a i h)
    (ncki : ¬ Clash A G D k i j a)
    (nckj : ¬ Clash A G D k j j i)
    (nckh : ¬ Clash A G D k h j k)
    (ncka : ¬ Clash A G D k a j h)
    (nchi : ¬ Clash A G D h i k a)
    (nchj : ¬ Clash A G D h j k i)
    (nchk : ¬ Clash A G D h k k j)
    (ncha : ¬ Clash A G D h a k h)
    (ncai : ¬ Clash A G D a i h a)
    (ncaj : ¬ Clash A G D a j h i)
    (ncak : ¬ Clash A G D a k h j)
    (ncah : ¬ Clash A G D a h h k) : False := by
  classical
  let mark (t : Fin n) := (A t i ∧ t ≠ a) ∨ (A t j ∧ t ≠ i) ∨ (A t k ∧ t ≠ j) ∨ (A t h ∧ t ≠ k) ∨ (A t a ∧ t ≠ h)
  let v (t : Fin n) := decide (mark t)
  have self (x z : Fin n) : ¬ Clash A G D x x z z := by
    rintro ⟨t,_,_,a,b⟩
    exact s.gap t x a b.1
  have onCycle {x z : Fin n} {bit : Bool} (lit : rows A (B G D) z x bit)
      (yes : ∀ t, A t x → t ≠ z → mark t)
      (offi : ¬ Clash A G D i x a z)
      (offj : ¬ Clash A G D j x i z)
      (offk : ¬ Clash A G D k x j z)
      (offh : ¬ Clash A G D h x k z)
      (offa : ¬ Clash A G D a x h z) :
      Active (rows A (B G D)) v z x bit := by
    refine ⟨lit,?_⟩
    intro t c q ne
    cases c with
    | true => exact decide_eq_true (yes t q ne)
    | false =>
      apply decide_eq_false
      rintro (⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩)
      · exact offi ⟨t,u,ne,anc,q⟩
      · exact offj ⟨t,u,ne,anc,q⟩
      · exact offk ⟨t,u,ne,anc,q⟩
      · exact offh ⟨t,u,ne,anc,q⟩
      · exact offa ⟨t,u,ne,anc,q⟩
  have i' := onCycle (x:=i) (z:=a) (bit:=true) ei
    (fun _ anc ne => .inl ⟨anc,ne⟩) (self i a) ncji ncki nchi ncai
  have j' := onCycle (x:=j) (z:=i) (bit:=false) ej
    (fun _ anc ne => .inr (.inl ⟨anc,ne⟩)) ncij (self j i) nckj nchj ncaj
  have k' := onCycle (x:=k) (z:=j) (bit:=true) ek
    (fun _ anc ne => .inr (.inr (.inl ⟨anc,ne⟩))) ncik ncjk (self k j) nchk ncak
  have h' := onCycle (x:=h) (z:=k) (bit:=false) eh
    (fun _ anc ne => .inr (.inr (.inr (.inl ⟨anc,ne⟩)))) ncih ncjh nckh (self h k) ncah
  have a' := onCycle (x:=a) (z:=h) (bit:=false) ea
    (fun _ anc ne => .inr (.inr (.inr (.inr (⟨anc,ne⟩))))) ncia ncja ncka ncha (self a h)
  exact s.cycles v a ((((i'.single.snoc j').snoc k').snoc h').snoc a')

/-- 5-cycle with signs ++--- in target order. -/
theorem fiveTestAdj (s : Screen n m A G D) (i j k h a : Fin n)
    (ei : A a i)
    (ej : A i j)
    (ek : B G D j k)
    (eh : B G D k h)
    (ea : B G D h a)
    (ncij : ¬ Clash A G D i j a i)
    (ncik : ¬ Clash A G D i k a j)
    (ncih : ¬ Clash A G D i h a k)
    (ncia : ¬ Clash A G D i a a h)
    (ncji : ¬ Clash A G D j i i a)
    (ncjk : ¬ Clash A G D j k i j)
    (ncjh : ¬ Clash A G D j h i k)
    (ncja : ¬ Clash A G D j a i h)
    (ncki : ¬ Clash A G D k i j a)
    (nckj : ¬ Clash A G D k j j i)
    (nckh : ¬ Clash A G D k h j k)
    (ncka : ¬ Clash A G D k a j h)
    (nchi : ¬ Clash A G D h i k a)
    (nchj : ¬ Clash A G D h j k i)
    (nchk : ¬ Clash A G D h k k j)
    (ncha : ¬ Clash A G D h a k h)
    (ncai : ¬ Clash A G D a i h a)
    (ncaj : ¬ Clash A G D a j h i)
    (ncak : ¬ Clash A G D a k h j)
    (ncah : ¬ Clash A G D a h h k) : False := by
  classical
  let mark (t : Fin n) := (A t i ∧ t ≠ a) ∨ (A t j ∧ t ≠ i) ∨ (A t k ∧ t ≠ j) ∨ (A t h ∧ t ≠ k) ∨ (A t a ∧ t ≠ h)
  let v (t : Fin n) := decide (mark t)
  have self (x z : Fin n) : ¬ Clash A G D x x z z := by
    rintro ⟨t,_,_,a,b⟩
    exact s.gap t x a b.1
  have onCycle {x z : Fin n} {bit : Bool} (lit : rows A (B G D) z x bit)
      (yes : ∀ t, A t x → t ≠ z → mark t)
      (offi : ¬ Clash A G D i x a z)
      (offj : ¬ Clash A G D j x i z)
      (offk : ¬ Clash A G D k x j z)
      (offh : ¬ Clash A G D h x k z)
      (offa : ¬ Clash A G D a x h z) :
      Active (rows A (B G D)) v z x bit := by
    refine ⟨lit,?_⟩
    intro t c q ne
    cases c with
    | true => exact decide_eq_true (yes t q ne)
    | false =>
      apply decide_eq_false
      rintro (⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩)
      · exact offi ⟨t,u,ne,anc,q⟩
      · exact offj ⟨t,u,ne,anc,q⟩
      · exact offk ⟨t,u,ne,anc,q⟩
      · exact offh ⟨t,u,ne,anc,q⟩
      · exact offa ⟨t,u,ne,anc,q⟩
  have i' := onCycle (x:=i) (z:=a) (bit:=true) ei
    (fun _ anc ne => .inl ⟨anc,ne⟩) (self i a) ncji ncki nchi ncai
  have j' := onCycle (x:=j) (z:=i) (bit:=true) ej
    (fun _ anc ne => .inr (.inl ⟨anc,ne⟩)) ncij (self j i) nckj nchj ncaj
  have k' := onCycle (x:=k) (z:=j) (bit:=false) ek
    (fun _ anc ne => .inr (.inr (.inl ⟨anc,ne⟩))) ncik ncjk (self k j) nchk ncak
  have h' := onCycle (x:=h) (z:=k) (bit:=false) eh
    (fun _ anc ne => .inr (.inr (.inr (.inl ⟨anc,ne⟩)))) ncih ncjh nckh (self h k) ncah
  have a' := onCycle (x:=a) (z:=h) (bit:=false) ea
    (fun _ anc ne => .inr (.inr (.inr (.inr (⟨anc,ne⟩))))) ncia ncja ncka ncha (self a h)
  exact s.cycles v a ((((i'.single.snoc j').snoc k').snoc h').snoc a')

/-- 6-cycle with signs +----- in target order. -/
theorem sixTest (s : Screen n m A G D) (i j k h a b : Fin n)
    (ei : A b i)
    (ej : B G D i j)
    (ek : B G D j k)
    (eh : B G D k h)
    (ea : B G D h a)
    (eb : B G D a b)
    (ncij : ¬ Clash A G D i j b i)
    (ncik : ¬ Clash A G D i k b j)
    (ncih : ¬ Clash A G D i h b k)
    (ncia : ¬ Clash A G D i a b h)
    (ncib : ¬ Clash A G D i b b a)
    (ncji : ¬ Clash A G D j i i b)
    (ncjk : ¬ Clash A G D j k i j)
    (ncjh : ¬ Clash A G D j h i k)
    (ncja : ¬ Clash A G D j a i h)
    (ncjb : ¬ Clash A G D j b i a)
    (ncki : ¬ Clash A G D k i j b)
    (nckj : ¬ Clash A G D k j j i)
    (nckh : ¬ Clash A G D k h j k)
    (ncka : ¬ Clash A G D k a j h)
    (nckb : ¬ Clash A G D k b j a)
    (nchi : ¬ Clash A G D h i k b)
    (nchj : ¬ Clash A G D h j k i)
    (nchk : ¬ Clash A G D h k k j)
    (ncha : ¬ Clash A G D h a k h)
    (nchb : ¬ Clash A G D h b k a)
    (ncai : ¬ Clash A G D a i h b)
    (ncaj : ¬ Clash A G D a j h i)
    (ncak : ¬ Clash A G D a k h j)
    (ncah : ¬ Clash A G D a h h k)
    (ncab : ¬ Clash A G D a b h a)
    (ncbi : ¬ Clash A G D b i a b)
    (ncbj : ¬ Clash A G D b j a i)
    (ncbk : ¬ Clash A G D b k a j)
    (ncbh : ¬ Clash A G D b h a k)
    (ncba : ¬ Clash A G D b a a h) : False := by
  classical
  let mark (t : Fin n) := (A t i ∧ t ≠ b) ∨ (A t j ∧ t ≠ i) ∨ (A t k ∧ t ≠ j) ∨ (A t h ∧ t ≠ k) ∨ (A t a ∧ t ≠ h) ∨ (A t b ∧ t ≠ a)
  let v (t : Fin n) := decide (mark t)
  have self (x z : Fin n) : ¬ Clash A G D x x z z := by
    rintro ⟨t,_,_,a,b⟩
    exact s.gap t x a b.1
  have onCycle {x z : Fin n} {bit : Bool} (lit : rows A (B G D) z x bit)
      (yes : ∀ t, A t x → t ≠ z → mark t)
      (offi : ¬ Clash A G D i x b z)
      (offj : ¬ Clash A G D j x i z)
      (offk : ¬ Clash A G D k x j z)
      (offh : ¬ Clash A G D h x k z)
      (offa : ¬ Clash A G D a x h z)
      (offb : ¬ Clash A G D b x a z) :
      Active (rows A (B G D)) v z x bit := by
    refine ⟨lit,?_⟩
    intro t c q ne
    cases c with
    | true => exact decide_eq_true (yes t q ne)
    | false =>
      apply decide_eq_false
      rintro (⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩|⟨anc,u⟩)
      · exact offi ⟨t,u,ne,anc,q⟩
      · exact offj ⟨t,u,ne,anc,q⟩
      · exact offk ⟨t,u,ne,anc,q⟩
      · exact offh ⟨t,u,ne,anc,q⟩
      · exact offa ⟨t,u,ne,anc,q⟩
      · exact offb ⟨t,u,ne,anc,q⟩
  have i' := onCycle (x:=i) (z:=b) (bit:=true) ei
    (fun _ anc ne => .inl ⟨anc,ne⟩) (self i b) ncji ncki nchi ncai ncbi
  have j' := onCycle (x:=j) (z:=i) (bit:=false) ej
    (fun _ anc ne => .inr (.inl ⟨anc,ne⟩)) ncij (self j i) nckj nchj ncaj ncbj
  have k' := onCycle (x:=k) (z:=j) (bit:=false) ek
    (fun _ anc ne => .inr (.inr (.inl ⟨anc,ne⟩))) ncik ncjk (self k j) nchk ncak ncbk
  have h' := onCycle (x:=h) (z:=k) (bit:=false) eh
    (fun _ anc ne => .inr (.inr (.inr (.inl ⟨anc,ne⟩)))) ncih ncjh nckh (self h k) ncah ncbh
  have a' := onCycle (x:=a) (z:=h) (bit:=false) ea
    (fun _ anc ne => .inr (.inr (.inr (.inr (.inl ⟨anc,ne⟩))))) ncia ncja ncka ncha (self a h) ncba
  have b' := onCycle (x:=b) (z:=a) (bit:=false) eb
    (fun _ anc ne => .inr (.inr (.inr (.inr (.inr (⟨anc,ne⟩)))))) ncib ncjb nckb nchb ncab (self b a)
  exact s.cycles v b (((((i'.single.snoc j').snoc k').snoc h').snoc a').snoc b')

end Eleven

#print axioms Eleven.fiveTest
#print axioms Eleven.fiveTestAlt
#print axioms Eleven.fiveTestAdj
#print axioms Eleven.sixTest
