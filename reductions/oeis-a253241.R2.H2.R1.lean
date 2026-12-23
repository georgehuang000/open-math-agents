import OMAReductions.R_oeis_a253241_R2

/-!
# Two steps before the exceptional case in base twelve

Credit: @georgehuang000 (AI-assisted).

For A253241, step R2.H2. We use the mirrored-sum formulation of
Wineondili in PR #190547, based on Ando's reverse-and-add criterion.
The two remaining orbit questions involve different initial sums.
All sums in this file are written in decimal.
-/

namespace OMA.R_oeis_a253241_R2_H2_R1

open OMA.S_oeis_a253241
open OMA.R_oeis_a253241_R2 (raw_bound zip_bound)

/-- Peel one low column and its reflected high column from an addition.
    The incoming high carry is recovered by trapping the shorter tail
    between zero and twice the place value. -/
private lemma peel {a b d p q f : ℕ} {s t u : List ℕ}
    (hp : p ≤ 1) (ha : a ≤ 22) (hb : b < 12) (_hd : d < 12)
    (hs : ∀ x ∈ s, x ≤ 22) (hu : ∀ x ∈ u, x < 12) (len : u.length = s.length)
    (lo : Nat.ofDigits 12 (a::s) + p =
      Nat.ofDigits 12 (b::t) + 12^(a::s).length*f)
    (hi : Nat.ofDigits 12 (a::s).reverse =
      Nat.ofDigits 12 (d::u).reverse + 12^(a::s).length*q) :
    ∃ p' q' : ℕ, p' ≤ 1 ∧ q' ≤ 1 ∧ a+p = b+12*p' ∧ a+q' = d+12*q ∧
      Nat.ofDigits 12 s+p' = Nat.ofDigits 12 t+12^s.length*f ∧
      Nat.ofDigits 12 s.reverse = Nat.ofDigits 12 u.reverse+12^s.length*q' := by
  rw [Nat.ofDigits_cons,Nat.ofDigits_cons,List.length_cons,pow_succ,
    Nat.mul_right_comm (12^s.length) 12 f] at lo
  rw [Nat.ofDigits_reverse_cons,Nat.ofDigits_reverse_cons,len,
    List.length_cons,pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add] at hi
  have hs' := raw_bound s.reverse (by simpa using hs)
  have hu' := Nat.ofDigits_lt_base_pow_length (b := 12) (l := u.reverse)
    (by decide) (by simpa using hu)
  rw [List.length_reverse] at hs' hu'
  rw [len] at hu'
  have l : a ≤ d + 12*q := by
    by_contra! h
    have w := Nat.mul_le_mul_left (12^s.length) (show d + 12*q + 1 ≤ a by omega)
    rw [Nat.mul_add, Nat.mul_one] at w
    omega
  have r : d+12*q ≤ a+1 := by
    by_contra! h
    have w := Nat.mul_le_mul_left (12^s.length) (show a+2 ≤ d+12*q by omega)
    rw [Nat.mul_add] at w
    omega
  refine ⟨(a+p)/12, d+12*q-a, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have := Nat.mul_le_mul_left (12^s.length) l
  rw [Nat.mul_sub]
  omega

private lemma raw_facts {n : ℕ} (hn : 0 < n) :
    let d := Nat.digits 12 n
    let s := d.zipWith (· + ·) d.reverse
    (∀ a ∈ s, a ≤ 22) ∧ s.reverse = s ∧ s.length = d.length ∧
      Nat.ofDigits 12 s = step n ∧ ∃ a t, s = a::t ∧ 0 < a := by
  intro d s
  have hd : ∀ a ∈ d, a ≤ 11 := fun _ ha =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 12) ha)
  refine ⟨zip_bound d d.reverse hd (by simpa using hd), ?_, by simp [s], ?_, ?_⟩
  · unfold s
    rw [List.reverse_zipWith (by simp),List.reverse_reverse]
    exact List.zipWith_comm_of_comm Nat.add_comm
  · unfold s
    rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp)]
    simp [d,step,reverseDigits,Nat.ofDigits_digits]
  · have nd : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
    have nz : d.getLast nd ≠ 0 := Nat.getLast_digit_ne_zero 12 hn.ne'
    have r : d.reverse = d.getLast nd :: d.dropLast.reverse := by
      conv => lhs; arg 1; rw [← List.dropLast_append_getLast nd]
      simp
    unfold s
    rw [r]
    obtain ⟨x,xs,hx⟩ : ∃ x xs, d=x::xs := List.exists_cons_of_ne_nil nd
    refine ⟨x + d.getLast nd, List.zipWith (· + ·) xs d.dropLast.reverse, ?_, by omega⟩
    have e := congrArg (fun z => List.zipWith (· + ·) z (d.getLast nd :: d.dropLast.reverse)) hx
    exact e

private lemma prepare {n : ℕ} (hn : 0 < n) :
    let s := (Nat.digits 12 n).zipWith (· + ·) (Nat.digits 12 n).reverse
    ∃ t : List ℕ, ∃ f : ℕ, f ≤ 1 ∧ t.length = s.length ∧
      (∀ a ∈ t, a < 12) ∧ Nat.digits 12 (step n) = t ++ (if f=0 then [] else [1]) ∧
      Nat.ofDigits 12 s = Nat.ofDigits 12 t + 12^s.length*f := by
  intro s
  let w := Nat.digits 12 (step n)
  obtain ⟨hs, _, hl, hv, _⟩ := raw_facts hn
  have le : s.length ≤ w.length := hl.le.trans (Nat.le_length_digits_le _ _ _ (Nat.le_add_right ..))
  have ht : ∀ b ∈ w, b < 12 := fun _ h => Nat.digits_lt_base (by decide) h
  have eq : Nat.ofDigits 12 s = Nat.ofDigits 12 w := hv.trans (Nat.ofDigits_digits ..).symm
  by_cases same : w.length = s.length
  · exact ⟨w,0,by decide,same,ht,by simp [w],by simpa using eq⟩
  let t := w.take s.length
  let u := w.drop s.length
  have split : w = t ++ u := (List.take_append_drop _ _).symm
  have len : t.length = s.length := by simp [t,Nat.min_eq_left le]
  have lim := raw_bound s hs
  rw [split,Nat.ofDigits_append,len] at eq
  have val : Nat.ofDigits 12 u = 1 := by
    have up : 12^s.length ≤ step n := by
      by_contra! h
      have l : w.length ≤ s.length := (Nat.digits_length_le_iff (by decide) _).mpr h
      omega
    have td : Nat.ofDigits 12 t < 12^s.length := by
      rw [← len]
      exact Nat.ofDigits_lt_base_pow_length (by decide) (fun x h => ht x (List.mem_of_mem_take h))
    have hw : Nat.ofDigits 12 s = step n := hv
    by_contra fail
    rcases show Nat.ofDigits 12 u = 0 ∨ 2 ≤ Nat.ofDigits 12 u by omega with h | h
    · rw [h,Nat.mul_zero] at eq
      omega
    · have := Nat.mul_le_mul_left (12^s.length) h
      omega
  have du : u = [1] := by
    have last : ∀ p : u ≠ [], u.getLast p ≠ 0 := by
      intro p
      have hw : w ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (show 0 < step n from Nat.add_pos_left hn _).ne'
      have hz : w.getLast hw ≠ 0 :=
        Nat.getLast_digit_ne_zero 12 (show step n ≠ 0 from (Nat.add_pos_left hn _).ne')
      have eqLast : ∀ e : List ℕ, e = t ++ u → ∀ he : e ≠ [], e.getLast he = u.getLast p := by
        rintro _ rfl he
        exact List.getLast_append_of_right_ne_nil _ _ p
      rwa [eqLast w split hw] at hz
    have back := Nat.digits_ofDigits 12 (by decide) u
      (fun _ h => ht _ (List.mem_of_mem_drop h)) last
    rw [val] at back
    exact back.symm.trans (by decide)
  exact ⟨t,1,by decide,len,fun _ h => ht _ (List.mem_of_mem_take h),
    split.trans (by simp [du]),by rwa [val] at eq⟩


/-- In the second addition the two carries admit seven transitions. -/
private lemma table {p q a p' q' b d : ℕ} (hp : p ≤ 1) (hq : q ≤ 1)
    (hp' : p' ≤ 1) (hq' : q' ≤ 1) (ha : a ≤ 22) (hb : b < 12) (hd : d < 12)
    (f : a + p = b + 12*p') (r : a + q' = d + 12*q)
    (hs : b+d = 0 ∨ b+d = 13) :
  (p = 0 ∧ q = 0 ∧ a = 0  ∧ p' = 0 ∧ q' = 0) ∨
  (p = 0 ∧ q = 0 ∧ a = 6  ∧ p' = 0 ∧ q' = 1) ∨
  (p = 0 ∧ q = 1 ∧ a = 12 ∧ p' = 1 ∧ q' = 0) ∨
  (p = 0 ∧ q = 1 ∧ a = 18 ∧ p' = 1 ∧ q' = 1) ∨
  (p = 1 ∧ q = 0 ∧ a = 6  ∧ p' = 0 ∧ q' = 0) ∨
  (p = 1 ∧ q = 1 ∧ a = 11 ∧ p' = 1 ∧ q' = 1) ∨
  (p = 1 ∧ q = 1 ∧ a = 18 ∧ p' = 1 ∧ q' = 0) := by
  have hp0 : p = 0 ∨ p = 1 := by omega
  have hq0 : q = 0 ∨ q = 1 := by omega
  rcases hp0 with rfl | rfl <;> rcases hq0 with rfl | rfl <;>
    simp <;> omega

/-- The invariant for the first overflow keeps track of a one-column delay.
    The integer r is the digit waiting on the high side. -/
private lemma propagate {p q p' q' P Q P' Q' r a b c d : ℕ}
    (hp : p ≤ 1) (hq : q ≤ 1) (hp' : p' ≤ 1) (hq' : q' ≤ 1)
    (hb : b < 12) (hd : d < 12) (ha : a ≤ 22)
    (lo : a+p=b+12*p') (hi : a+q'=d+12*q) (eq : c=b+r)
    (inv : (P=0 ∧ Q=0 ∧ r+p=q) ∨ (P+Q=1 ∧ r+p=q+6) ∨
      (P=1 ∧ Q=1 ∧ p=0 ∧ q=1 ∧ r=0))
    (e :
  (P = 0 ∧ Q = 0 ∧ c = 0  ∧ P' = 0 ∧ Q' = 0) ∨
  (P = 0 ∧ Q = 0 ∧ c = 6  ∧ P' = 0 ∧ Q' = 1) ∨
  (P = 0 ∧ Q = 1 ∧ c = 12 ∧ P' = 1 ∧ Q' = 0) ∨
  (P = 0 ∧ Q = 1 ∧ c = 18 ∧ P' = 1 ∧ Q' = 1) ∨
  (P = 1 ∧ Q = 0 ∧ c = 6  ∧ P' = 0 ∧ Q' = 0) ∨
  (P = 1 ∧ Q = 1 ∧ c = 11 ∧ P' = 1 ∧ Q' = 1) ∨
  (P = 1 ∧ Q = 1 ∧ c = 18 ∧ P' = 1 ∧ Q' = 0)) :
    (a=0 ∨ a=6 ∨ a=11 ∨ a=17) ∧
    ((P'=0 ∧ Q'=0 ∧ d+p'=q') ∨ (P'+Q'=1 ∧ d+p'=q'+6) ∨
      (P'=1 ∧ Q'=1 ∧ p'=0 ∧ q'=1 ∧ d=0)) := by
  have hp01 : p' = 0 ∨ p' = 1 := by omega
  rcases hp01 with h|h <;> rcases e with ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
    simp at inv ⊢ <;> omega

private lemma no_shift {p q p' q' a b c d : ℕ}
    (hp : p ≤ 1) (_hq : q ≤ 1) (_hp' : p' ≤ 1) (hq' : q' ≤ 1)
    (lo : a+p=b+12*p') (hi : a+q'=d+12*q) (eq : c=b+d)
    (e : c=0 ∨ c=6 ∨ c=11 ∨ c=12 ∨ c=18) :
    a%3 ≠ 1 := by
  rcases e with rfl|rfl|rfl|rfl|rfl <;> omega

private lemma first_sum {p' q' a b c d f : ℕ}
    (hf : f ≤ 1) (_hp' : p' ≤ 1) (hq' : q' ≤ 1) (hb : b < 12)
    (hd : d < 12) (pos : 0 < a) (ha : a ≤ 22)
    (lo : a+0=b+12*p') (hi : a+q'=d+12*f) (eq : c=b+(if f=0 then d else f))
    (e : c=0 ∨ c=6) : a = if f=0 then 3 else 17 := by
  by_cases h : f=0 <;> simp [h] at eq ⊢ <;> omega

/-- Process the two additions together. The high input digit is delayed by
    one position exactly when the intermediate word grew by one digit. -/
private lemma walk {f : ℕ} (hf : f ≤ 1)
    {s t u R v w : List ℕ} {p q P Q r : ℕ}
    (lt : t.length = s.length) (lu : u.length = s.length)
    (lv : v.length = R.length) (lw : w.length = R.length)
    (hs : ∀ x ∈ s, x ≤ 22) (ht : ∀ x ∈ t, x < 12) (hu : ∀ x ∈ u, x < 12)
    (hR : ∀ x ∈ R, x ≤ 22) (hv : ∀ x ∈ v, x < 12) (hw : ∀ x ∈ w, x < 12)
    (hp : p ≤ 1) (hq : q ≤ 1) (hP : P ≤ 1) (hQ : Q ≤ 1)
    (link : R = (t ++ if f=0 then [] else [1]).zipWith (· + ·)
      ((if f=0 then [] else [r]) ++ u))
    (lo : Nat.ofDigits 12 s+p = Nat.ofDigits 12 t+12^s.length*f)
    (hi : Nat.ofDigits 12 s.reverse = Nat.ofDigits 12 u.reverse+12^s.length*q)
    (Lo : Nat.ofDigits 12 R+P = Nat.ofDigits 12 v+12^R.length*0)
    (Hi : Nat.ofDigits 12 R.reverse = Nat.ofDigits 12 w.reverse+12^R.length*Q)
    (bad : ∀ x ∈ v.zipWith (· + ·) w, x=0 ∨ x=13)
    (inv : f=1 → (P=0 ∧ Q=0 ∧ r+p=q) ∨ (P+Q=1 ∧ r+p=q+6) ∨
      (P=1 ∧ Q=1 ∧ p=0 ∧ q=1 ∧ r=0)) :
    (∀ a ∈ s, (f=0 → a%3 ≠ 1) ∧ (f=1 → a=0 ∨ a=6 ∨ a=11 ∨ a=17)) ∧
    (∀ a l, s=a::l → 0<a → p=0 → q=f → P=0 → Q=0 → r=f →
      a = if f=0 then 3 else 17) := by
  induction s generalizing t u R v w p q P Q r with
  | nil => simp
  | cons a s ih =>
    obtain _ | ⟨b,t⟩ := t
    · simp at lt
    obtain _ | ⟨d,u⟩ := u
    · simp at lu
    let c := b + if f=0 then d else r
    let R' := (t ++ if f=0 then [] else [1]).zipWith (· + ·)
      ((if f=0 then [] else [d]) ++ u)
    have eR : R=c::R' := by
      rw [link]
      by_cases e : f=0 <;> simp [e,R',c]
    rw [eR] at lv lw hR Lo Hi
    obtain _ | ⟨x,v⟩ := v
    · simp at lv
    obtain _ | ⟨y,w⟩ := w
    · simp at lw
    simp only [List.length_cons,Nat.succ.injEq] at lt lu lv lw
    simp only [List.forall_mem_cons] at hs ht hu hR hv hw
    simp only [List.zipWith_cons_cons,List.forall_mem_cons] at bad
    obtain ⟨p',q',hp',hq',L,H,lo',hi'⟩ := peel hp hs.1 ht.1 hu.1 hs.2 hu.2 lu lo hi
    obtain ⟨P',Q',hP',hQ',A,B,Lo',Hi'⟩ := peel hP hR.1 hv.1 hw.1 hR.2 hw.2 lw Lo Hi
    have edge := table hP hQ hP' hQ' hR.1 hv.1 hw.1 A B bad.1
    have shifted (e : f=1) := propagate hp hq hp' hq' ht.1 hu.1 hs.1 L H
      (show c=b+r by simp [c,e]) (inv e) edge
    have tail := ih (r:=d) lt lu lv lw hs.2 ht.2 hu.2 hR.2 hv.2 hw.2
      hp' hq' hP' hQ' rfl lo' hi' Lo' Hi' bad.2 (fun e => (shifted e).2)
    constructor
    · rw [List.forall_mem_cons]
      refine ⟨⟨?_,fun e => (shifted e).1⟩,tail.1⟩
      intro e
      apply no_shift hp hq hp' hq' L H (show c=b+d by simp [c,e])
      rcases edge with h|h|h|h|h|h|h <;> simp [h.2.2.1]
    · rintro a' l eq pos rfl rfl rfl rfl rfl
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      apply first_sum hf hp' hq' ht.1 hu.1 pos hs.1 L H (show c=_ by rfl)
      simp at edge
      rcases edge with h|h
      · exact Or.inl h.1
      · exact Or.inr h.1

/-- An exceptional row has only two kinds of grandparent. -/
theorem two_steps {n : ℕ} (hn : 0 < n)
    (bad : let d := Nat.digits 12 (step (step n))
           ∀ x ∈ d.zipWith (· + ·) d.reverse, x=0 ∨ x=13) :
    let d := Nat.digits 12 n
    let s := d.zipWith (· + ·) d.reverse
    (s.head? = some 3 ∧ ∀ a ∈ s, a%3 ≠ 1) ∨
    (s.head? = some 17 ∧ ∀ a ∈ s, a=0 ∨ a=6 ∨ a=11 ∨ a=17) := by
  intro d s
  have hy : 0 < step n := Nat.add_pos_left hn _
  obtain ⟨hs,rs,_,_,a,l,e,ha⟩ := raw_facts hn
  obtain ⟨hR,rR,_,_,_⟩ := raw_facts hy
  obtain ⟨t,f,hf,lt,ht,dt,et⟩ := prepare hn
  obtain ⟨v,g,hg,lv,hv,dv,ev⟩ := prepare hy
  dsimp only at bad
  rw [dv] at bad
  have g0 : g=0 := by
    by_contra eg
    simp only [if_neg eg,List.reverse_append,List.reverse_singleton] at bad
    cases v with
    | nil => simp at bad
    | cons x v =>
      have hx := hv x (by simp)
      have := bad (x+1) (by simp)
      omega
  subst g
  simp only [if_true,List.append_nil] at bad
  have link : (Nat.digits 12 (step n)).zipWith (· + ·) (Nat.digits 12 (step n)).reverse =
      (t ++ if f=0 then [] else [1]).zipWith (· + ·)
        ((if f=0 then [] else [f]) ++ t.reverse) := by
    rw [dt]
    rcases show f=0 ∨ f=1 by omega with e₀|e₁
    · simp [e₀]
    · simp [e₁]
  obtain ⟨all,head⟩ := walk (p:=0) (q:=f) (P:=0) (Q:=0) (r:=f)
    (u:=t.reverse) (w:=v.reverse) hf lt (by simpa using lt)
    lv (by simpa using lv) hs ht (by simpa using ht) hR hv (by simpa using hv)
    (by decide) hf (by decide) (by decide) link
    (by simpa using et) (by rw [rs,List.reverse_reverse]; exact et)
    (by simpa using ev) (by rw [rR,List.reverse_reverse]; exact ev)
    bad (by intro; exact Or.inl ⟨rfl,rfl,rfl⟩)
  have first : s.head? = some (if f=0 then 3 else 17) := by
    have eq := head a l e ha rfl rfl rfl rfl rfl
    change s=a::l at e
    rw [e,List.head?_cons,eq]
  rcases show f=0 ∨ f=1 by omega with h|h
  · exact Or.inl ⟨by simpa [h] using first,fun x hx => (all x hx).1 h⟩
  · exact Or.inr ⟨by simpa [h] using first,fun x hx => (all x hx).2 h⟩

/-- No extra leading digit in the intermediate row. -/
def H1 : Prop := ∀ k : ℕ,
  let d := Nat.digits 12 (step^[k] 237)
  let s := d.zipWith (· + ·) d.reverse
  s.head? = some 3 → ∃ a ∈ s, a%3=1

/-- One extra leading digit in the intermediate row. -/
def H2 : Prop := ∀ k : ℕ,
  let d := Nat.digits 12 (step^[k] 237)
  let s := d.zipWith (· + ·) d.reverse
  s.head? = some 17 → ∃ a ∈ s, a ≠ 0 ∧ a ≠ 6 ∧ a ≠ 11 ∧ a ≠ 17

theorem main : H1 → H2 → OMA.R_oeis_a253241_R2.H2 := by
  intro h₁ h₂ k
  have pos : ∀ j : ℕ, 0 < step^[j] 237 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [Function.iterate_succ_apply']; exact Nat.add_pos_left ih _
  match k with
  | 0 => exact ⟨10, by decide, by decide, by decide⟩
  | 1 => exact ⟨21, by decide, by decide, by decide⟩
  | k+2 =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    by_contra fail
    have bad : let d := Nat.digits 12 (step (step (step^[k] 237)))
               ∀ x ∈ d.zipWith (· + ·) d.reverse, x=0 ∨ x=13 := by
      intro d x hx
      by_contra! he
      exact fail ⟨x,hx,he⟩
    rcases two_steps (pos k) bad with ⟨e,h⟩|⟨e,h⟩
    · obtain ⟨a,ha,v⟩ := h₁ k e
      exact h a ha v
    · obtain ⟨a,ha,v⟩ := h₂ k e
      have := h a ha
      omega

end OMA.R_oeis_a253241_R2_H2_R1
