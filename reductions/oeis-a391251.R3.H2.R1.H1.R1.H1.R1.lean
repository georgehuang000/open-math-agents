import OMAReductions.R_oeis_a391251_R3_H2_R1_H1_R1

/-!
# Square-root windows and a carry obstruction for odd powers of three

Credit: @georgehuang000 (AI-assisted). We use the prefix condition and
auxiliary lemmas of @minimumnz's parent reduction and its predecessor.
In any window of length 4^r, fewer than 4·2^r indices pass the prefix
tests. The count also applies to c·b^(2t) for odd b > 1 and odd c,
with the prefix width adjusted by v₂(b²−1). We use integer determinants
in successively narrower strips. For 3^(2t+1) a further bit forces a
large carry after removing the outer bits and the central pair.
Two arithmetic exclusions remain.
-/

namespace OMA.R_oeis_a391251_R3_H2_R1_H1_R1_H1_R1

open OMA.R_oeis_a391251_R3_H2_R1_H1_R1 (mantissa rev_inj)
open OMA.R_oeis_a391251_R3_H2_R1 (leading_block)

/-- A monotone list whose labels identify residue classes has few entries.
The rank of the label can increase at most H times. Equal labels require
the quotient of the index by H to increase instead. -/
private lemma chain {S : Finset ℕ} {j f : ℕ → ℕ} {H : ℕ} (hH : 0 < H)
    (hj : ∀ x ∈ S, H ≤ j x ∧ j x < 2*H*H)
    (inc : ∀ x ∈ S, ∀ y ∈ S, x < y → j x < j y)
    (mono : ∀ x ∈ S, ∀ y ∈ S, x < y → f x ≤ f y)
    (code : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ j x % H = j y % H) :
    S.card+2 ≤ 3*H := by
  classical
  let rank := fun x => (Finset.range H).filter fun r => ∃ u ∈ S, j u%H=r ∧ f u<f x
  let tag := fun x => (rank x).card + j x/H
  have strict : ∀ x ∈ S, ∀ y ∈ S, x < y → tag x < tag y := by
    intro x hx y hy xy
    have hxy := inc x hx y hy xy
    have le : j x/H ≤ j y/H := Nat.div_le_div_right hxy.le
    unfold tag
    rcases (mono x hx y hy xy).eq_or_lt with eq|lt
    · have e := (code x hx y hy).mp eq
      have lt' : j x/H < j y/H := by
        by_contra! bad
        have b := Nat.mod_add_div (j x) H
        rw [e,le.antisymm bad,Nat.mod_add_div] at b
        omega
      have rs : rank x = rank y := by simp only [rank,eq]
      rw [rs]
      omega
    · have sub : rank x ⊂ rank y := by
        constructor
        · intro r hr
          obtain ⟨hh,u,hu,e,k⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨hh,u,hu,e,k.trans lt⟩
        · intro rev
          have z : j x%H ∈ rank y :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hH),x,hx,rfl,lt⟩
          obtain ⟨_,u,hu,e,k⟩ := Finset.mem_filter.mp (rev z)
          exact k.ne ((code u hu x hx).mpr e)
      exact Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card sub) le
  have out : S.card ≤ (Finset.Ico 1 (3*H-1)).card := by
    apply Finset.card_le_card_of_injOn tag
    · intro x hx
      have z : (rank x).card < H := by
        have sub : rank x ⊂ Finset.range H := by
          refine ⟨Finset.filter_subset ..,?_⟩
          intro rev
          obtain ⟨_,u,hu,e,k⟩ := Finset.mem_filter.mp
            (rev (Finset.mem_range.mpr (Nat.mod_lt (j x) hH)))
          exact k.ne ((code u hu x hx).mpr e)
        simpa using Finset.card_lt_card sub
      have lo : 1 ≤ j x/H := (Nat.le_div_iff_mul_le hH).mpr (by simpa using (hj x hx).1)
      have hi := (Nat.div_lt_iff_lt_mul hH).mpr (hj x hx).2
      exact Finset.mem_Ico.mpr (by unfold tag; omega)
    · intro x hx y hy e
      rcases lt_trichotomy x y with l|eq|r
      · exact ((strict x hx y hy l).ne e).elim
      · exact eq
      · exact ((strict y hy x hx r).ne e.symm).elim
  rw [Nat.card_Ico] at out
  omega

private lemma same_class {P v d w a x y : ℕ} (odd : Odd w) (e : P=2^v*w) :
    (a+P*x) % 2^(v+d) = (a+P*y) % 2^(v+d) ↔ x % 2^d = y % 2^d := by
  have go : ∀ i j : ℕ, i ≤ j →
      ((a+P*i) ≡ (a+P*j) [MOD 2^(v+d)] ↔ i ≡ j [MOD 2^d]) := by
    intro i j ij
    rw [Nat.modEq_iff_dvd' (show a+P*i ≤ a+P*j by gcongr),Nat.modEq_iff_dvd' ij,
      show a+P*j-(a+P*i)=P*j-P*i by omega,←Nat.mul_sub,pow_add,e,Nat.mul_assoc,
      Nat.mul_dvd_mul_iff_left (by positivity)]
    exact ⟨((Nat.coprime_two_left.mpr odd).pow_left d).dvd_of_dvd_mul_left,
      fun h => dvd_mul_of_dvd_right h _⟩
  rcases le_total x y with l|r
  · exact go x y l
  · exact eq_comm.trans ((go y x r).trans eq_comm)

/-- On a line with step P we can read the prefix for level v₂(P)+d
as soon as the grid index is at least 2^d. Charge the earlier sites
separately, even if the original window starts at zero. -/
private lemma line_count {S : Finset ℕ} {A P d : ℕ} {j : ℕ → ℕ} {Y : ℕ → ℝ}
    (pp : 0 < P) (param : ∀ x ∈ S, x=A+P*j x ∧ j x < 2*2^d*2^d)
    (slope : (∀ x ∈ S, ∀ y ∈ S, x < y → Y x ≤ Y y) ∨
      (∀ x ∈ S, ∀ y ∈ S, x < y → Y y ≤ Y x))
    (labels : ∀ l : ℕ, ∃ f : ℕ → ℕ, ∀ x ∈ S, 2^l ≤ x → ∀ y ∈ S, 2^l ≤ y →
      (Y x ≤ Y y → f x ≤ f y) ∧ (f x = f y ↔ x%2^l = y%2^l)) :
    S.card+2 ≤ 4*2^d := by
  obtain ⟨v,w,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd pp.ne'
  have ij : ∀ x ∈ S, ∀ y ∈ S, x < y → j x < j y := by
    intro x hx y hy h
    rw [(param x hx).1,(param y hy).1] at h
    exact (Nat.mul_lt_mul_left pp).mp (Nat.add_lt_add_iff_left.mp h)
  let Q := fun x => 2^d ≤ j x
  have early : (S.filter (fun x => ¬ Q x)).card ≤ 2^d := by
    refine le_trans ?_ (Finset.card_range (2^d)).le
    apply Finset.card_le_card_of_injOn j
    · exact fun x hx => Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hx).2)
    · intro x hx y hy eq
      have ex := (param x (Finset.mem_filter.mp hx).1).1
      have ey := (param y (Finset.mem_filter.mp hy).1).1
      rw [eq] at ex
      exact ex.trans ey.symm
  let T := S.filter Q
  have sub : T ⊆ S := Finset.filter_subset ..
  have lj : ∀ x ∈ T, 2^d ≤ j x ∧ j x < 2*2^d*2^d :=
    fun x hx => ⟨(Finset.mem_filter.mp hx).2,(param x (sub hx)).2⟩
  have inc : ∀ x ∈ T, ∀ y ∈ T, x < y → j x < j y :=
    fun x hx y hy => ij x (sub hx) y (sub hy)
  have pv : 2^v ≤ P := Nat.le_of_dvd pp ⟨w,e⟩
  have cut : ∀ x ∈ T, 2^(v+d) ≤ x := by
    intro x hx
    rw [pow_add]
    exact (Nat.mul_le_mul pv (lj x hx).1).trans
      ((Nat.le_add_left ..).trans_eq (param x (sub hx)).1.symm)
  obtain ⟨f,hf⟩ := labels (v+d)
  have st : ∀ x ∈ T, ∀ y ∈ T, (Y x ≤ Y y → f x ≤ f y) ∧
      (f x = f y ↔ j x%2^d = j y%2^d) := by
    intro x hx y hy
    obtain ⟨h1,h2⟩ := hf x (sub hx) (cut x hx) y (sub hy) (cut y hy)
    refine ⟨h1,h2.trans ?_⟩
    have ce := same_class (a:=A) (x:=j x) (y:=j y) (d:=d) odd e
    rw [← (param x (sub hx)).1,← (param y (sub hy)).1] at ce
    exact ce
  have late : T.card+2 ≤ 3*2^d := by
    rcases slope with up|down
    · exact chain (f:=f) (by positivity) lj inc
        (fun x hx y hy lt => (st x hx y hy).1 (up x (sub hx) y (sub hy) lt))
        (fun x hx y hy => (st x hx y hy).2)
    · let top := T.sup f
      have le : ∀ x ∈ T, f x ≤ top := fun _ hx => Finset.le_sup hx
      apply chain (f:=fun x => top-f x) (by positivity) lj inc
      · exact fun x hx y hy lt => Nat.sub_le_sub_left
          ((st y hy x hx).1 (down x (sub hx) y (sub hy) lt)) _
      · intro x hx y hy
        rw [← (st x hx y hy).2]
        have := le x hx
        have := le y hy
        omega
  have := Finset.card_filter_add_card_filter_not (s:=S) Q
  unfold T at late
  omega

/-- Order the vertices before estimating the determinant. The two
horizontal gaps then add to less than the width of the window. -/
private lemma ordered_area {S : Finset ℕ} {Y : ℕ → ℝ}
    {H N p q z : ℕ} (hH : 0 < H)
    (span : ∀ x ∈ S, ∀ y ∈ S, x < y+N)
    (close : ∀ x ∈ S, ∀ y ∈ S, |Y x-Y y| * (2*H)<1)
    (hp : p ∈ S) (hq : q ∈ S) (hz : z ∈ S) (pq : p ≤ q) (qz : q ≤ z) :
    |(Y z-Y p)*(q-(p:ℝ))-(Y q-Y p)*(z-(p:ℝ))| * (2*H) < N := by
  have h2 : (0:ℝ)<2*H := by positivity
  have l : 0 ≤ (q:ℝ)-p := sub_nonneg.mpr (by exact_mod_cast pq)
  have r : 0 ≤ (z:ℝ)-q := sub_nonneg.mpr (by exact_mod_cast qz)
  have len : (z:ℝ)<p+N := by exact_mod_cast span z hz p hp
  rw [show (Y z-Y p)*(q-(p:ℝ))-(Y q-Y p)*(z-(p:ℝ)) =
      (Y z-Y q)*(q-(p:ℝ))-(Y q-Y p)*(z-(q:ℝ)) by ring]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sub ..) h2.le) ?_
  rw [add_mul,abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg r,
      mul_right_comm _ ((q:ℝ)-p),mul_right_comm _ ((z:ℝ)-q)]
  exact lt_of_le_of_lt
    (add_le_add (mul_le_of_le_one_left l (close z hz q hq).le)
      (mul_le_of_le_one_left r (close q hq p hp).le)) (by linarith)

/-- If a lattice segment has many integral subdivisions, the whole
residue class must lie on its line. A nonzero determinant would be
a multiple of H*g, larger than the area permitted by the prefixes. -/
private lemma flat_pair {S : Finset ℕ} {Y : ℕ → ℝ} {Z : ℕ → ℕ} {α β : ℝ}
    {H R N p q g : ℕ} (hH : 0 < H) (size : N=H*H*(R*R))
    (coord : ∀ x ∈ S, Y x=α*x+β-Z x)
    (span : ∀ x ∈ S, ∀ y ∈ S, x < y+N)
    (same : ∀ x ∈ S, ∀ y ∈ S, x%H=y%H)
    (close : ∀ x ∈ S, ∀ y ∈ S, |Y x-Y y| * (2*H)<1)
    (hp : p ∈ S) (hq : q ∈ S) (pq : p<q) (zpq : Z p ≤ Z q)
    (big : R*R ≤ 2*g) (dx : H*g ∣ q-p) (dy : g ∣ Z q-Z p) :
    ∀ z ∈ S, (Y z-Y p)*(q-(p:ℝ))=(Y q-Y p)*(z-(p:ℝ)) := by
  obtain ⟨m,hm⟩ := dx
  obtain ⟨n,hn⟩ := dy
  have mm : (q:ℝ)-p=(H:ℝ)*g*m := by
    rw [← Nat.cast_sub pq.le]
    exact_mod_cast hm
  have nn : (Z q:ℝ)-Z p=(g:ℝ)*n := by
    rw [← Nat.cast_sub zpq]
    exact_mod_cast hn
  intro z hz
  obtain ⟨l,hl⟩ := (Nat.modEq_iff_dvd).mp (show p ≡ z [MOD H] from same p hp z hz)
  have ll : (z:ℝ)-p=(H:ℝ)*l := by exact_mod_cast hl
  let D : ℤ := l*n-(m:ℤ)*(Z z-(Z p:ℤ))
  have det : (Y z-Y p)*(q-(p:ℝ))-(Y q-Y p)*(z-(p:ℝ))=(H:ℝ)*g*D := by
    have a : Y z-Y p=α*((z:ℝ)-p)-((Z z:ℝ)-Z p) := by
      rw [coord z hz,coord p hp]
      ring
    have b : Y q-Y p=α*((q:ℝ)-p)-((Z q:ℝ)-Z p) := by
      rw [coord q hq,coord p hp]
      ring
    rw [a,b,mm,ll,nn]
    unfold D
    push_cast
    ring
  by_cases zero : D=0
  · rw [zero,Int.cast_zero,mul_zero] at det
    exact sub_eq_zero.mp det
  have up : |(H:ℝ)*g*D| * (2*H) < N := by
    rw [← det]
    rcases le_total z p with zp|pz
    · have a := ordered_area hH span close hz hp hq zp pq.le
      rw [show (Y q-Y z)*(p-(z:ℝ))-(Y p-Y z)*(q-(z:ℝ)) =
          (Y z-Y p)*(q-(p:ℝ))-(Y q-Y p)*(z-(p:ℝ)) by ring] at a
      exact a
    rcases le_total q z with qz|zq
    · exact ordered_area hH span close hp hq hz pq.le qz
    · rw [abs_sub_comm]
      exact ordered_area hH span close hp hz hq pz zq
  have lo : (1:ℝ) ≤ |(D:ℝ)| := by exact_mod_cast Int.one_le_abs zero
  have minN : N ≤ H*H*(2*g) := size.le.trans (Nat.mul_le_mul_left _ big)
  have bound : (N:ℝ) ≤ |(H:ℝ)*g*D| * (2*H) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (H:ℝ)*g by positivity)]
    calc
      (N:ℝ) ≤ H*H*(2*(g:ℝ)) := by exact_mod_cast minN
      _ = (H:ℝ)*g*1*(2*H) := by ring
      _ ≤ _ := by gcongr
  exact (up.not_ge bound).elim

/-- Reduce the slope after dividing the horizontal coordinate by H.
The inherited bound on the gcd limits the number of lattice sites. -/
private lemma grid_param {S : Finset ℕ} {Z : ℕ → ℕ} {H a b L : ℕ} (hH : 0 < H)
    (ab : a<b) (hb : b ∈ S) (range : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (div : ∀ x ∈ S, H ∣ x-a)
    (cap : ∀ g, H*g ∣ b-a → g ∣ Z b-Z a → g < L)
    (line : ∀ x ∈ S, (x-a)*(Z b-Z a)=(b-a)*(Z x-Z a)) :
    ∃ P : ℕ, 0<P ∧ ∃ j : ℕ → ℕ, ∀ x ∈ S, x=a+P*j x ∧ j x < L := by
  let u := (b-a)/H
  let z := Z b-Z a
  let g := Nat.gcd u z
  have hu : b-a=H*u := (Nat.mul_div_cancel' (div b hb)).symm
  have pu : 0 < u := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, Nat.mul_zero] at hu
    omega
  have pg : 0 < g := Nat.gcd_pos_of_pos_left z pu
  let v := u/g
  let w := z/g
  have eu : g*v=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u z)
  have ez : g*w=z := Nat.mul_div_cancel' (Nat.gcd_dvd_right u z)
  have cv : v.Coprime w := Nat.coprime_div_gcd_div_gcd pg
  have pv : 0 < v := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.mul_zero] at eu
    omega
  have gl : g<L := cap g ⟨v,by rw [hu,Nat.mul_assoc,eu]⟩ ⟨w,ez.symm⟩
  let P := H*v
  have pp : 0<P := Nat.mul_pos hH pv
  have last : b-a=P*g := by
    rw [hu,← eu]
    unfold P
    ring
  refine ⟨P,pp,fun x => (x-a)/P,?_⟩
  intro x hx
  obtain ⟨ax,xb⟩ := range x hx
  obtain ⟨t,ht⟩ := div x hx
  have row : t*w=v*(Z x-Z a) := by
    have e := line x hx
    change (x-a)*z=_ at e
    rw [ht,hu,←eu,←ez] at e
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hH pg)
    calc
      H*g*(t*w) = H*t*(g*w) := by ring
      _ = _ := e
      _ = _ := by ring
  obtain ⟨t',eq⟩ := cv.dvd_of_dvd_mul_right (show v ∣ t*w from ⟨_,row⟩)
  have dx : P ∣ x-a := ⟨t', by rw [ht,eq,←Nat.mul_assoc]⟩
  constructor
  · rw [Nat.mul_div_cancel' dx, Nat.add_sub_of_le ax]
  · have up := Nat.sub_le_sub_right xb a
    rw [last] at up
    have : (x-a)/P ≤ P*g/P := Nat.div_le_div_right up
    rw [Nat.mul_div_cancel_left _ pp] at this
    exact lt_of_le_of_lt this gl

/-- A flat class has an increasing or decreasing mantissa and its
horizontal coordinates lie on a short arithmetic progression. -/
private lemma flat_count {S : Finset ℕ} {Y : ℕ → ℝ} {Z : ℕ → ℕ} {α β : ℝ}
    {H p q d : ℕ} (hH : 0 < H) (pq : p<q)
    (coord : ∀ x ∈ S, Y x=α*x+β-Z x) (zm : Monotone Z)
    (same : ∀ x ∈ S, ∀ y ∈ S, x%H=y%H)
    (labels : ∀ l : ℕ, ∃ f : ℕ → ℕ, ∀ x ∈ S, 2^l ≤ x → ∀ y ∈ S, 2^l ≤ y →
      (Y x ≤ Y y → f x ≤ f y) ∧ (f x = f y ↔ x%2^l = y%2^l))
    (cap : ∀ x ∈ S, ∀ y ∈ S, x<y → ∀ g, H*g ∣ y-x → g ∣ Z y-Z x → g<2*2^d*2^d)
    (line : ∀ z ∈ S, (Y z-Y p)*(q-(p:ℝ))=(Y q-Y p)*(z-(p:ℝ))) :
    S.card+2 ≤ 4*2^d := by
  have pos : 0<(q:ℝ)-p := sub_pos.mpr (by exact_mod_cast pq)
  let c := (Y q-Y p)/(q-(p:ℝ))
  have lin : ∀ x ∈ S, ∀ y ∈ S, Y y-Y x=c*((y:ℝ)-x) := by
    intro x hx y hy
    unfold c
    rw [div_mul_eq_mul_div,eq_div_iff pos.ne']
    linear_combination line y hy - line x hx
  rcases S.eq_empty_or_nonempty with empty|ne
  · have : 0 < 2^d := by positivity
    rw [empty,Finset.card_empty]
    omega
  let a := S.min' ne
  let b := S.max' ne
  have ha := S.min'_mem ne
  have hb := S.max'_mem ne
  have range : ∀ x ∈ S, a ≤ x ∧ x ≤ b := fun x hx => ⟨S.min'_le x hx,S.le_max' x hx⟩
  by_cases ab : a < b
  · have dl : ∀ x ∈ S, H ∣ x-a :=
      fun x hx => (Nat.modEq_iff_dvd' (range x hx).1).mp (same a ha x hx)
    have zline : ∀ x ∈ S, ((Z x:ℝ)-Z a)=(α-c)*((x:ℝ)-a) := by
      intro x hx
      have e := lin a ha x hx
      rw [coord x hx,coord a ha] at e
      linear_combination -e
    have grid : ∀ x ∈ S, (x-a)*(Z b-Z a)=(b-a)*(Z x-Z a) := by
      intro x hx
      have ax := (range x hx).1
      have g : ((x:ℝ)-a)*((Z b:ℝ)-Z a)=((b:ℝ)-a)*((Z x:ℝ)-Z a) := by
        rw [zline x hx,zline b hb]
        ring
      rw [←Nat.cast_sub ax,←Nat.cast_sub (zm ab.le),←Nat.cast_sub ab.le,
        ←Nat.cast_sub (zm ax)] at g
      exact_mod_cast g
    obtain ⟨P,pp,j,hj⟩ := grid_param hH ab hb range dl (cap a ha b hb ab) grid
    apply line_count (Y:=Y) pp hj _ labels
    rcases le_total 0 c with up|down
    · left
      intro x hx y hy lt
      rw [← sub_nonneg,lin x hx y hy]
      exact mul_nonneg up (sub_nonneg.mpr (by exact_mod_cast lt.le))
    · right
      intro x hx y hy lt
      rw [← sub_nonpos,lin x hx y hy]
      exact mul_nonpos_of_nonpos_of_nonneg down (sub_nonneg.mpr (by exact_mod_cast lt.le))
  · have small : S.card ≤ 1 := Finset.card_le_one.mpr (by
      intro x hx y hy
      have := range x hx
      have := range y hy
      omega)
    have : 0 < 2^d := by positivity
    omega

private lemma refine_residue {x y k : ℕ} (low : x%2^k=y%2^k)
    (high : (x/2^k)%2=(y/2^k)%2) :
    x%2^(k+1)=y%2^(k+1) := by
  have d : 2^k ∣ 2^(k+1) := pow_dvd_pow _ (by omega)
  have e : x%2^(k+1)/2^k=y%2^(k+1)/2^k := by
    rw [pow_succ',Nat.mod_mul_left_div_self,Nat.mod_mul_left_div_self,high]
  have recx := Nat.mod_add_div (x%2^(k+1)) (2^k)
  rw [e,Nat.mod_mod_of_dvd _ d,low,←Nat.mod_mod_of_dvd y d,Nat.mod_add_div] at recx
  exact recx.symm

/-- If the class is not flat, no long lattice segment survives. Dividing
it into its two subclasses then passes exactly the needed bound on
subdivisions to each child. -/
private lemma node {N : ℕ} {S : Finset ℕ} {Y : ℕ → ℝ} {Z : ℕ → ℕ} {α β : ℝ}
    (zm : Monotone Z) (k r : ℕ) (size : N=2^k*2^k*(2^r*2^r))
    (coord : ∀ x ∈ S, Y x=α*x+β-Z x)
    (span : ∀ x ∈ S, ∀ y ∈ S, x < y+N)
    (same : ∀ x ∈ S, ∀ y ∈ S, x%2^k=y%2^k)
    (close : ∀ l : ℕ, ∀ x ∈ S, 2^l ≤ x → ∀ y ∈ S, 2^l ≤ y → x%2^l=y%2^l →
      |Y x-Y y| * (2*((2^l:ℕ):ℝ))<1)
    (labels : ∀ l : ℕ, ∃ f : ℕ → ℕ, ∀ x ∈ S, 2^l ≤ x → ∀ y ∈ S, 2^l ≤ y →
      (Y x ≤ Y y → f x ≤ f y) ∧ (f x = f y ↔ x%2^l = y%2^l))
    (cap : ∀ x ∈ S, ∀ y ∈ S, x<y → ∀ g, 2^k*g ∣ y-x → g ∣ Z y-Z x →
      g < 2*2^r*2^r) :
    S.card+1 ≤ 4*2^r := by
  induction r using Nat.strong_induction_on generalizing k S with
  | h r ih =>
    let B := fun x => 2^k ≤ x
    let T := S.filter B
    have st : T ⊆ S := Finset.filter_subset ..
    have late : ∀ x ∈ T, 2^k ≤ x := fun _ h => (Finset.mem_filter.mp h).2
    have small : (S.filter (fun x => ¬ B x)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
      have e := same x hx y hy
      rwa [Nat.mod_eq_of_lt (lt_of_not_ge ex),Nat.mod_eq_of_lt (lt_of_not_ge ey)] at e
    suffices T.card+2 ≤ 4*2^r by
      have count := Finset.card_filter_add_card_filter_not (s:=S) B
      unfold T at this
      omega
    have cc : ∀ x ∈ T, Y x=α*x+β-Z x := fun x hx => coord x (st hx)
    have sp : ∀ x ∈ T, ∀ y ∈ T, x < y+N := fun x hx y hy => span x (st hx) y (st hy)
    have sm : ∀ x ∈ T, ∀ y ∈ T, x%2^k=y%2^k := fun x hx y hy => same x (st hx) y (st hy)
    by_cases next : ∀ x ∈ T, ∀ y ∈ T, x<y → ∀ g, 2^k*g ∣ y-x → g ∣ Z y-Z x → 2*g < 2^r*2^r
    · cases r with
      | zero =>
        have card : T.card ≤ 1 := by
          have no : ∀ x ∈ T, ∀ y ∈ T, ¬ x<y := by
            intro x hx y hy lt
            have dx := (Nat.modEq_iff_dvd' lt.le).mp (sm x hx y hy)
            have := next x hx y hy lt 1 (by simpa using dx) (one_dvd _)
            simp at this
          exact Finset.card_le_one.mpr (fun x hx y hy =>
            le_antisymm (le_of_not_gt (no y hy x hx)) (le_of_not_gt (no x hx y hy)))
        simp only [pow_zero]
        omega
      | succ r =>
        have sub : ∀ U : Finset ℕ, U ⊆ T →
            (∀ x ∈ U, ∀ y ∈ U, (x/2^k)%2=(y/2^k)%2) → U.card+1 ≤ 4*2^r := by
          intro U ut res
          have us := ut.trans st
          apply ih r (Nat.lt_succ_self r) (k+1)
          · rw [size,pow_succ,pow_succ]
            ring
          · exact fun x hx => coord x (us hx)
          · exact fun x hx y hy => span x (us hx) y (us hy)
          · exact fun x hx y hy => refine_residue (same x (us hx) y (us hy)) (res x hx y hy)
          · exact fun l x hx a y hy b => close l x (us hx) a y (us hy) b
          · intro l
            obtain ⟨f,hf⟩ := labels l
            exact ⟨f,fun x hx a y hy b => hf x (us hx) a y (us hy) b⟩
          · intro x hx y hy lt g a b
            have h := next x (ut hx) y (ut hy) lt g
              (dvd_trans (Nat.mul_dvd_mul_right (pow_dvd_pow 2 (Nat.le_succ k)) g) a) b
            rw [pow_succ] at h
            nlinarith
        let P := fun x => (x/2^k)%2=0
        have L := sub (T.filter P) (Finset.filter_subset _ _) (by
          intro x hx y hy
          exact ((Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hy).2.symm)
        have R := sub (T.filter fun x => ¬ P x) (Finset.filter_subset _ _) (by
          intro x hx y hy
          have lx := (Finset.mem_filter.mp hx).2
          have ly := (Finset.mem_filter.mp hy).2
          unfold P at lx ly
          omega)
        have := Finset.card_filter_add_card_filter_not (s:=T) P
        rw [pow_succ]
        omega
    · push Not at next
      obtain ⟨p,hp,q,hq,pq,g,dx,dy,big⟩ := next
      have line := flat_pair (by positivity) size cc sp sm
        (fun x hx y hy => close k x (st hx) (late x hx) y (st hy) (late y hy) (sm x hx y hy))
        hp hq pq (zm pq.le) big dx dy
      apply flat_count (by positivity) pq cc zm sm _
        (fun x hx y hy => cap x (st hx) y (st hy)) line
      intro l
      obtain ⟨f,hf⟩ := labels l
      exact ⟨f,fun x hx a y hy b => hf x (st hx) a y (st hy) b⟩

private lemma root_bound {N : ℕ} {S : Finset ℕ} {Y : ℕ → ℝ} {Z : ℕ → ℕ} {α β : ℝ}
    (zm : Monotone Z) (r : ℕ) (size : N=2^r*2^r)
    (coord : ∀ x ∈ S, Y x=α*x+β-Z x)
    (span : ∀ x ∈ S, ∀ y ∈ S, x < y+N)
    (close : ∀ l : ℕ, ∀ x ∈ S, 2^l ≤ x → ∀ y ∈ S, 2^l ≤ y → x%2^l=y%2^l →
      |Y x-Y y| * (2*((2^l:ℕ):ℝ))<1)
    (labels : ∀ l : ℕ, ∃ f : ℕ → ℕ, ∀ x ∈ S, 2^l ≤ x → ∀ y ∈ S, 2^l ≤ y →
      (Y x ≤ Y y → f x ≤ f y) ∧ (f x = f y ↔ x%2^l = y%2^l)) :
    S.card < 4*2^r := by
  apply node zm 0 r (by simpa only [pow_zero,one_mul] using size)
    coord span (by intro x _ y _; rw [pow_zero]; omega) close labels
  intro x hx y hy lt g dx _
  rw [pow_zero,one_mul] at dx
  have e := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dx
  have b := span y hy x hx
  have z : g < N := by omega
  exact z.trans_le (by rw [size]; gcongr; omega)

/-- For odd b > 1 put h = v₂(b²−1). The last k+h digits of c·b^(2t)
determine exactly t modulo 2^k for any odd multiplier c. -/
private lemma odd_tails {b c h k t u : ℕ} (bb : 1 < b) (ob : Odd b) (oc : Odd c)
    (eh : h = padicValNat 2 (b^2-1)) :
    c*b^(2*t) % 2^(k+h) = c*b^(2*u) % 2^(k+h) ↔ t%2^k=u%2^k := by
  have nb : ¬2 ∣ b := by rw [Nat.odd_iff] at ob; omega
  have two : padicValNat 2 2 = 1 := padicValNat.self (by decide)
  have val : ∀ n : ℕ, n ≠ 0 →
      padicValNat 2 (b^(2*n)-1) = h + padicValNat 2 n := by
    intro n hn
    have e := padicValNat.pow_two_sub_one bb nb (by decide : 2 ≠ 0) (by decide)
    have v := padicValNat.pow_two_sub_one bb nb
      (by omega : 2*n ≠ 0) ⟨n,by omega⟩
    rw [padicValNat.mul (by decide) hn,two] at v
    omega
  have go : ∀ t u : ℕ, t ≤ u →
      (c*b^(2*t) ≡ c*b^(2*u) [MOD 2^(k+h)] ↔ t ≡ u [MOD 2^k]) := by
    intro t u le
    rcases le.eq_or_lt with rfl|lt
    · exact iff_of_true (Nat.ModEq.refl _) (Nat.ModEq.refl _)
    have p : 1 < b^(2*(u-t)) := one_lt_pow₀ bb (by omega)
    have eq : c*b^(2*u)-c*b^(2*t) = c*b^(2*t)*(b^(2*(u-t))-1) := by
      rw [Nat.mul_sub,mul_one,Nat.mul_assoc,←pow_add,show 2*t+2*(u-t)=2*u by omega]
    have co := (Nat.coprime_two_left.mpr (oc.mul (ob.pow (n:=2*t)))).pow_left (k+h)
    have l : c*b^(2*t) ≤ c*b^(2*u) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.modEq_iff_dvd' l,eq, Nat.modEq_iff_dvd' lt.le]
    have iff : 2^(k+h) ∣ c*b^(2*t)*(b^(2*(u-t))-1) ↔ 2^(k+h) ∣ b^(2*(u-t))-1 :=
      ⟨co.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
    rw [iff,padicValNat_dvd_iff_le (by omega : b^(2*(u-t))-1 ≠ 0),
      padicValNat_dvd_iff_le (by omega : u-t ≠ 0),val _ (by omega)]
    omega
  rcases le_total t u with a|a
  · exact go t u a
  · exact eq_comm.trans ((go u t a).trans eq_comm)

private lemma height_ge_three {b h : ℕ} (bb : 1 < b) (ob : Odd b)
    (eh : h = padicValNat 2 (b^2-1)) : 3 ≤ h := by
  have p : 1 < b^2 := one_lt_pow₀ bb (by decide)
  rw [eh]
  exact (padicValNat_dvd_iff_le (by omega : b^2-1 ≠ 0)).mp (Nat.eight_dvd_sq_sub_one_of_odd ob)

private lemma height_three : padicValNat 2 (3^2-1) = 3 := by
  have two : padicValNat 2 2 = 1 := padicValNat.self (by decide)
  rw [show 3^2-1=2*(2*2) by rfl,padicValNat.mul (by decide) (by decide),
      padicValNat.mul (by decide) (by decide),two]

private lemma tails {t u k : ℕ} :
    3^(2*t+1) % 2^(k+3)=3^(2*u+1) % 2^(k+3) ↔ t%2^k=u%2^k := by
  rw [pow_succ',pow_succ' (3:ℕ) (2*u)]
  exact odd_tails (b:=3) (c:=3) (by decide) (by decide) (by decide) height_three.symm

private lemma block_length {s x : ℕ} (h : 2^s ≤ x) :
    (Nat.digits 2 x).length=(Nat.digits 2 (x/2^s)).length+s := by
  let j := (Nat.digits 2 (x/2^s)).length
  have p : 0 < x/2^s := Nat.div_pos h (by positivity)
  have lo := Nat.base_pow_length_digits_le 2 _ (by decide) p.ne'
  have u : x < 2^j*2^s := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (Nat.lt_base_pow_length_digits (by decide))
  have v : 2^s*2^j ≤ 2*x := by
    have ht := Nat.mul_le_mul_left (2^s) lo
    exact ht.trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
  have le : (Nat.digits 2 x).length ≤ j+s := (Nat.digits_length_le_iff (by decide) _).mpr
    (by rw [pow_add]; exact u)
  have lt : s+j < (Nat.digits 2 x).length+1 := by
    by_contra! e
    have w := Nat.pow_le_pow_right (by decide : 0<2) e
    rw [pow_succ',pow_add] at w
    have := Nat.lt_base_pow_length_digits (m:=x) (by decide : 1<2)
    omega
  change (Nat.digits 2 x).length=j+s
  omega

private lemma phase {s x : ℕ} (h : 2^s ≤ x) :
    let j := (Nat.digits 2 (x/2^s)).length
    Real.log (x:ℝ)/Real.log 2 - (Nat.digits 2 x).length =
      Real.log ((x:ℝ)/2^j)/Real.log 2 - s := by
  intro j
  have len : (Nat.digits 2 x).length=j+s := block_length h
  have lp : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,len]
  push_cast
  field_simp
  ring

private lemma thin {A B H : ℝ} (hh : 0 < H) (ap : 0 < A) (bp : 0 < B)
    (bl : 4*H ≤ B) (lt : A<B+1) :
    (Real.log A/Real.log 2-Real.log B/Real.log 2)*(2*H)<1 := by
  have l2 : 1/2 ≤ Real.log 2 := by
    have e := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at e ⊢
    linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ub := Real.log_le_sub_one_of_pos (div_pos ap bp)
  rw [Real.log_div ap.ne' bp.ne'] at ub
  have u : Real.log A - Real.log B < 1/(4*H) := by
    have d : A/B < (B+1)/B := (div_lt_div_iff_of_pos_right bp).mpr lt
    rw [add_div,div_self bp.ne'] at d
    exact lt_of_lt_of_le (show Real.log A - Real.log B < 1/B by linarith)
      (one_div_le_one_div_of_le (by positivity) bl)
  rw [←sub_div,div_mul_eq_mul_div,div_lt_iff₀ h2,one_mul]
  have h := (lt_div_iff₀ (by positivity : 0 < 4*H)).mp u
  linarith

private lemma prefix_relation {k x y : ℕ} (hx : 2^(k+3) ≤ x) (hy : 2^(k+3) ≤ y) :
    let L := fun t : ℕ => (Nat.digits 2 (t/2^(k+3))).length
    let Y := fun t : ℕ => Real.log (t:ℝ)/Real.log 2 - (Nat.digits 2 t).length
    (Y x ≤ Y y → x/2^(L x) ≤ y/2^(L y)) ∧
    (x/2^(L x) = y/2^(L y) → |Y x-Y y| * (2*((2^k:ℕ):ℝ))<1) := by
  intro L Y
  let A := (x:ℝ)/2^(L x)
  let B := (y:ℝ)/2^(L y)
  obtain ⟨ap,al,_,ax,xa⟩ := mantissa hx
  obtain ⟨bp,bl,_,by',yb⟩ := mantissa hy
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ay : Y x=Real.log A/Real.log 2-(k+3:ℕ) := phase hx
  have byy : Y y=Real.log B/Real.log 2-(k+3:ℕ) := phase hy
  rw [ay,byy]
  constructor
  · intro h
    have ll : Real.log A ≤ Real.log B := (div_le_div_iff_of_pos_right h2).mp (by linarith only [h])
    have le : A ≤ B := (Real.log_le_log_iff ap bp).mp ll
    have e : ((x/2^(L x):ℕ):ℝ)<((y/2^(L y):ℕ):ℝ)+1 :=
      lt_of_le_of_lt (ax.trans le) yb
    exact Nat.le_of_lt_succ (by exact_mod_cast e)
  · intro eq
    change ((x/2^(L x):ℕ):ℝ) ≤ A at ax
    change A < ((x/2^(L x):ℕ):ℝ)+1 at xa
    rw [eq] at ax xa
    have h : A < B+1 := lt_of_lt_of_le xa (add_le_add_left by' 1)
    have j : B < A+1 := lt_of_lt_of_le yb (add_le_add_left ax 1)
    have a4 : 4*(2:ℝ)^k ≤ A := by rw [pow_add] at al; unfold A L; norm_num at al;linarith
    have b4 : 4*(2:ℝ)^k ≤ B := by rw [pow_add] at bl; unfold B L; norm_num at bl;linarith
    rw [sub_sub_sub_cancel_right]
    push_cast
    rcases le_total (Real.log B/Real.log 2) (Real.log A/Real.log 2) with t|t
    · rw [abs_of_nonneg (sub_nonneg.mpr t)]
      exact thin (by positivity) ap bp b4 h
    · rw [abs_of_nonpos (sub_nonpos.mpr t),neg_sub]
      exact thin (by positivity) bp ap a4 j

/-- Uniform bound for every odd base b > 1, odd multiplier c and every
starting position a. Only the tests of width h+k with 2^k ≤ t are used.
This includes t=0, where the test is vacuous. -/
theorem odd_geometric_windows (b c h r a : ℕ) (S : Finset ℕ) (bb : 1 < b)
    (ob : Odd b) (oc : Odd c) (eh : h = padicValNat 2 (b^2-1))
    (tests : ∀ t ∈ S, a ≤ t ∧ t < a+4^r ∧
      let x := c*b^(2*t)
      ∀ k : ℕ, 2^k ≤ t →
        let s := k+h
        2^s ≤ x ∧ x/2^((Nat.digits 2 (x/2^s)).length) =
          Nat.ofDigits 2 (Nat.digitsAppend 2 s (x%2^s)).reverse) :
    S.card < 4*2^r := by
  let X := fun t : ℕ => c*b^(2*t)
  let Z := fun t => (Nat.digits 2 (X t)).length
  let Y := fun t => Real.log (X t:ℝ)/Real.log 2 - Z t
  let F := fun k t => X t/2^((Nat.digits 2 (X t/2^(k+h))).length)
  let A := Real.log b / Real.log 2
  let C := Real.log c / Real.log 2
  have cp : 0 < c := by rw [Nat.odd_iff] at oc; omega
  have bp : 0 < b := by omega
  have zm : Monotone Z := fun x y hh => Nat.le_length_digits_le _ _ _
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_right bp (by omega)))
  have coord : ∀ x ∈ S, Y x=2*A*x+C-Z x := by
    intro x _
    unfold Y X A C
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    ring
  have seg : ∀ x ∈ S, ∀ y ∈ S, x < y+4^r := by
    intro x hx y hy
    exact (tests x hx).2.1.trans_le (Nat.add_le_add_right (tests y hy).1 _)
  have small : ∀ k : ℕ, ∀ x ∈ S, 2^k ≤ x → ∀ y ∈ S, 2^k ≤ y →
      (Y x ≤ Y y → F k x ≤ F k y) ∧ (F k x=F k y ↔ x%2^k=y%2^k) ∧
      (F k x=F k y → |Y x-Y y| * (2*((2^k:ℕ):ℝ))<1) := by
    intro k x hx kx y hy ky
    obtain ⟨lx,ex⟩ := (tests x hx).2.2 k kx
    obtain ⟨ly,ey⟩ := (tests y hy).2.2 k ky
    have hh := height_ge_three bb ob eh
    have ke : k+h=k+(h-3)+3 := by omega
    have pr := prefix_relation (k:=k+(h-3)) (x:=X x) (y:=X y)
      (by rw [← ke]; exact lx) (by rw [← ke]; exact ly)
    rw [← ke] at pr
    refine ⟨pr.1,?_,?_⟩
    · unfold F X
      rw [ex,ey,←odd_tails bb ob oc eh]
      exact ⟨rev_inj (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)),
        fun e => by rw [e]⟩
    · intro e
      refine lt_of_le_of_lt ?_ (pr.2 e)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right k (h-3)))
        (by norm_num)
  apply root_bound zm r (by rw [←mul_pow];rfl) coord seg
  · intro k x hx kx y hy ky e
    obtain ⟨_,eq,w⟩ := small k x hx kx y hy ky
    exact w (eq.mpr e)
  · intro k
    exact ⟨F k,fun x hx kx y hy ky =>
      ⟨(small k x hx kx y hy ky).1,(small k x hx kx y hy ky).2.1⟩⟩

/-- The short outer tests for 3^(2t+1) have fewer than 4·2^r
matches in any window of length 4^r. -/
theorem square_root_windows (r a : ℕ) (S : Finset ℕ)
    (tests : ∀ t ∈ S, a ≤ t ∧ t < a+4^r ∧
      let x := 3^(2*t+1)
      ∀ k : ℕ, 2^k ≤ t →
        let s := k+3
        2^s ≤ x ∧ x/2^((Nat.digits 2 (x/2^s)).length) =
          Nat.ofDigits 2 (Nat.digitsAppend 2 s (x%2^s)).reverse) :
    S.card < 4*2^r := by
  apply odd_geometric_windows 3 3 3 r a S (by decide) (by decide) (by decide) height_three.symm
  intro t ht
  simpa only [pow_succ' (3:ℕ) (2*t)] using tests t ht

/-- Full binary palindromes in any odd geometric sequence with odd
square ratio satisfy the same uniform bound. -/
theorem palindromic_windows (b c r a : ℕ) (S : Finset ℕ) (bb : 1 < b)
    (ob : Odd b) (oc : Odd c)
    (pal : ∀ t ∈ S, a ≤ t ∧ t < a+4^r ∧
      Nat.digits 2 (c*b^(2*t)) = (Nat.digits 2 (c*b^(2*t))).reverse) :
    S.card < 4*2^r := by
  let h := padicValNat 2 (b^2-1)
  have bp : 1 < b^2 := one_lt_pow₀ bb (by decide)
  have cp : 0 < c := by rw [Nat.odd_iff] at oc; omega
  have hv : 2^h ∣ b^2-1 :=
    (padicValNat_dvd_iff_le (by omega : b^2-1 ≠ 0)).mpr le_rfl
  have hb := Nat.le_of_dvd (by omega : 0 < b^2-1) hv
  have growth : ∀ t : ℕ, t*2^h+1 ≤ (b^2)^t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      calc
        (t+1)*2^h+1 ≤ t*2^h+b^2 := by rw [add_mul,one_mul];omega
        _ ≤ (t*2^h+1)*b^2 := by
          rw [add_mul,one_mul]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  apply odd_geometric_windows b c h r a S bb ob oc rfl
  intro t ht
  obtain ⟨lo,hi,p⟩ := pal t ht
  refine ⟨lo,hi,?_⟩
  intro x k hk s
  have hx : 2^s ≤ x := by
    unfold s x
    rw [pow_add,pow_mul]
    exact (Nat.mul_le_mul_right _ hk).trans ((Nat.le_succ _).trans
      ((growth t).trans (Nat.le_mul_of_pos_left _ cp)))
  exact ⟨hx,leading_block x s _ (Nat.mod_lt _ (by positivity)) hx rfl p⟩

private theorem fold_as_digits (x m : ℕ) :
    let w := Nat.digitsAppend 2 m (x % 2^m)
    w.length = m ∧ (∀ a ∈ w ++ w.reverse, a < 2) ∧
      Nat.ofDigits 2 (w ++ w.reverse) = (x % 2^m + 2^m * Nat.ofDigits 2 (Nat.digitsAppend 2 m (x % 2^m)).reverse) := by
  let w := Nat.digitsAppend 2 m (x % 2^m)
  have len : w.length = m := Nat.length_digitsAppend (by decide : 1 < 2) m
    (Nat.mod_lt _ (by positivity))
  have lim : ∀ a ∈ w, a < 2 := fun a h => Nat.lt_of_mem_digitsAppend (by decide) m a h
  refine ⟨len, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with l | r
    · exact lim a l
    · exact lim a (List.mem_reverse.mp r)
  · change Nat.ofDigits 2 (w ++ w.reverse) = _
    rw [Nat.ofDigits_append, len]
    have low : Nat.ofDigits 2 w = x % 2^m := by
      unfold w
      rw [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
    rw [low]

theorem fold_dvd_iff (t m : ℕ)
    (len : (Nat.digits 2 (3^(2*t+1))).length = 2*m) :
    3^(t+1) ∣ ((3^(2*t+1)) % 2^m + 2^m * Nat.ofDigits 2 (Nat.digitsAppend 2 m ((3^(2*t+1)) % 2^m)).reverse) ↔ ((3^(2*t+1)) % 2^m + 2^m * Nat.ofDigits 2 (Nat.digitsAppend 2 m ((3^(2*t+1)) % 2^m)).reverse) = 3^(2*t+1) := by
  let x := 3^(2*t+1)
  let B := 2^m
  let D := 3^(t+1)
  let y := (x % 2^m + 2^m * Nat.ofDigits 2 (Nat.digitsAppend 2 m (x % 2^m)).reverse)
  have xpos : 0 < x := by unfold x; positivity
  have xd : D ∣ x := pow_dvd_pow 3 (by omega : t+1 ≤ 2*t+1)
  have bx : B*B ≤ 2*x := by
    have q := Nat.base_pow_length_digits_le 2 x (by decide) (by omega)
    rw [show (Nat.digits 2 x).length = 2*m from len, two_mul, pow_add] at q
    exact q
  have dd : D*D = 3*x := by
    unfold x D
    rw [← pow_add, show t+1+(t+1)=2*t+1+1 by omega, pow_succ, Nat.mul_comm]
  have bd : B ≤ D := by
    by_contra! h
    have u := Nat.mul_le_mul h.le h.le
    omega
  have small : B*B ≤ B*D := Nat.mul_le_mul_left _ bd
  have xsmall : x < B*D := by
    have q := Nat.lt_base_pow_length_digits (m := x) (by decide : 1 < 2)
    rw [show (Nat.digits 2 x).length = 2*m from len, two_mul, pow_add] at q
    exact lt_of_lt_of_le q small
  have ysmall : y < B*D := by
    obtain ⟨wl, hw, he⟩ := fold_as_digits x m
    have q := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2) hw
    rw [he, List.length_append, List.length_reverse, wl, pow_add] at q
    exact lt_of_lt_of_le q small
  change D ∣ y ↔ y = x
  constructor
  · intro yh
    have cop : B.Coprime D := ((by decide : Nat.Coprime 2 3).pow_left m).pow_right _
    have bres : y ≡ x [MOD B] := by
      unfold Nat.ModEq y B
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have dres : y ≡ x [MOD D] :=
      (Nat.modEq_zero_iff_dvd.mpr yh).trans (Nat.modEq_zero_iff_dvd.mpr xd).symm
    exact ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨bres,dres⟩).eq_of_lt_of_lt
      ysmall xsmall
  · rintro eq
    rw [eq]
    exact xd

theorem palindrome_of_dvd (t m : ℕ)
    (len : (Nat.digits 2 (3^(2*t+1))).length = 2*m)
    (dv : 3^(t+1) ∣ ((3^(2*t+1)) % 2^m + 2^m * Nat.ofDigits 2 (Nat.digitsAppend 2 m ((3^(2*t+1)) % 2^m)).reverse)) :
    (Nat.digits 2 (3^(2*t+1))).reverse = Nat.digits 2 (3^(2*t+1)) := by
  let x := 3^(2*t+1)
  let w := Nat.digitsAppend 2 m (x % 2^m)
  obtain ⟨wl, hw, he⟩ := fold_as_digits x m
  have e : w ++ w.reverse = Nat.digits 2 x := by
    apply Nat.ofDigits_inj_of_len_eq (b := 2) (by decide) _ hw
      (fun a h => Nat.digits_lt_base (by decide) h)
    · rw [he, Nat.ofDigits_digits]
      exact (fold_dvd_iff t m len).mp dv
    · rw [List.length_append, List.length_reverse, wl, ← two_mul]
      exact len.symm
  change (Nat.digits 2 x).reverse = Nat.digits 2 x
  rw [← e, List.reverse_append, List.reverse_reverse]

private lemma scale_power {s x : ℕ} (h : 2^s ≤ x) :
    2^s*2^((Nat.digits 2 (x/2^s)).length) = 2^((Nat.digits 2 x).length) := by
  rw [block_length h,add_comm _ s,pow_add]

private lemma rev_three (k : ℕ) :
    Nat.ofDigits 2 (Nat.digitsAppend 2 (k+3) 3).reverse=3*2^(k+1) := by
  have h : Nat.digitsAppend 2 (k+3) 3 = [1,1] ++ List.replicate (k+1) 0 := by
    rw [Nat.digitsAppend,show Nat.digits 2 3=[1,1] by decide]
    simp
  rw [h,List.reverse_append,List.reverse_replicate,Nat.ofDigits_append,
    Nat.ofDigits_replicate_zero,List.length_replicate,zero_add,Nat.mul_comm]
  rfl

/-- The next prefix beyond the required tests cannot still be 110...0.
Indeed, the corresponding suffix 00...011 would force t to be divisible
by a power of two larger than t. -/
private lemma prefix_gap {t m X B : ℕ} (ht : 20 ≤ t)
    (xe : X=3^(2*t+1)) (be : B=2^m) (len : (Nat.digits 2 X).length=2*m)
    (pal : Nat.digits 2 X=(Nat.digits 2 X).reverse) :
    6*(B*B) ≤ 8*X ∧ 8*X < 7*(B*B) ∧ B*B+12*t*(B*B) ≤ 16*t*X := by
  have huge : ∀ s, s ≤ 2*t+1 → 2^s ≤ X := by
    intro s h
    rw [xe]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have scale : ∀ s, s ≤ 2*t+1 → 2^s*2^((Nat.digits 2 (X/2^s)).length)=B*B := by
    intro s hs
    rw [scale_power (huge s hs),len,be,two_mul,pow_add]
  have h3 : X%2^3=3 := by
    rw [xe]
    exact (tails (k:=0) (u:=0) (t:=t)).mpr (by rw [pow_zero];omega)
  let U := 2^((Nat.digits 2 (X/2^3)).length)
  have triple : X/U=6 := leading_block X 3 3 (by decide) (huge _ (by omega)) h3 pal
  have scaleU : 8*U=B*B := scale 3 (by omega)
  have lo : 6*U ≤ X := (Nat.le_div_iff_mul_le (by unfold U;positivity)).mp triple.ge
  have hi : X < 7*U := (Nat.div_lt_iff_lt_mul (by unfold U;positivity)).mp
    (show X/U < 7 by omega)
  refine ⟨by omega,by omega,?_⟩
  let k := Nat.log 2 t+1
  have kt : t < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have tk : 2^k ≤ 2*t := by
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have h := huge (k+3) (by
    have := Nat.log_lt_self 2 (show t≠0 by omega)
    unfold k
    omega)
  let P := 2^(k+1)
  let Q := 2^((Nat.digits 2 (X/2^(k+3))).length)
  have eq : 4*P*Q=B*B := by
    have a := scale (k+3) (by
      have := Nat.log_lt_self 2 (show t≠0 by omega)
      unfold k
      omega)
    rw [show 4*P=2^(k+3) by unfold P; rw [show k+3=k+1+2 by omega,pow_add];ring]
    exact a
  have ne : X/Q≠3*P := by
    intro e
    have l := leading_block X (k+3) _ (Nat.mod_lt _ (by positivity)) h rfl pal
    have b : 3 < 2^(k+3) := lt_of_lt_of_le (by decide : 3<2^3)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have rev := rev_inj (Nat.mod_lt _ (by positivity)) b
      (l.symm.trans (e.trans (rev_three k).symm))
    have same := (tails (k:=k) (t:=t) (u:=0)).mp (by
      rw [←xe,rev]
      exact (Nat.mod_eq_of_lt b).symm)
    rw [Nat.mod_eq_of_lt kt,Nat.zero_mod] at same
    omega
  have qpos : 0<Q := by unfold Q;positivity
  have g : 3*P ≤ X/Q := (Nat.le_div_iff_mul_le qpos).mpr (by
    rw [Nat.mul_assoc] at eq ⊢
    omega)
  have more := (Nat.le_div_iff_mul_le qpos).mp (show 3*P+1 ≤ X/Q by omega)
  have small : 4*P ≤ 16*t := by unfold P;rw [pow_succ];omega
  have low : B*B ≤ 16*t*Q := eq.ge.trans (Nat.mul_le_mul_right _ small)
  have tail := Nat.mul_le_mul_left (16*t) more
  rw [←eq]
  rw [←eq] at low
  nlinarith only [low,tail]

private lemma power_growth {t : ℕ} (ht : 100 ≤ t) :
    50*t*(50*t)*2^t < 3^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    rw [pow_succ,pow_succ]
    have a : 50*(t+1)*(50*(t+1))*2 ≤ 50*t*(50*t)*3 := by nlinarith
    have b := Nat.mul_le_mul_right (2^t) a
    nlinarith only [b,ih]

/-- With B=2^m the square root 3^t is B/2+d. The square term alone
has a carry of at least 3·2^t into the high half. -/
private lemma offset {t B X D : ℕ} (ht : 100 ≤ t) (bd : 2*D=B)
    (square : X=3*(3^t)*(3^t)) (limit : X<B*B)
    (near : 6*(B*B) ≤ 8*X) (far : 8*X < 7*(B*B))
    (away : B*B+12*t*(B*B) ≤ 16*t*X) :
    ∃ d, 3^t=D+d ∧ 0<d ∧ 24*d<B ∧ B<50*t*d ∧ B*2^t < d*d := by
  have b : 3^t<B := by
    by_contra! e
    have le := Nat.mul_le_mul e e
    nlinarith only [le,limit,square]
  have bp : 0<B := lt_trans (by positivity) b
  have dsq : D*D ≤ 3^t*3^t := by
    rw [←bd] at near
    nlinarith only [near,square]
  have dl : D ≤ 3^t := by
    by_contra! bad
    exact (Nat.mul_self_lt_mul_self bad).not_ge dsq
  obtain ⟨d,dec⟩ := Nat.exists_eq_add_of_le dl
  have exp : 4*X=3*(B*B)+12*d*(B+d) := by rw [square,dec,←bd];ring
  have guard : B*B ≤ 48*t*d*(B+d) := by
    have p := congrArg (fun x => 4*t*x) exp
    nlinarith only [p,away]
  have pd : 0<d := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero,zero_mul] at guard
    exact (Nat.mul_pos bp bp).not_ge guard
  have up : 24*d < B := by
    apply (Nat.mul_lt_mul_right bp).mp
    nlinarith only [far,exp,Nat.zero_le (d*d)]
  have bound : B < 50*t*d := by
    have l := Nat.mul_lt_mul_of_pos_left up (show 0 < 2*t*d by positivity)
    apply (Nat.mul_lt_mul_right bp).mp
    nlinarith only [l,guard]
  have grow := (power_growth ht).trans b
  have l := Nat.mul_lt_mul_of_pos_right grow (Nat.mul_pos pd pd)
  have v := Nat.mul_lt_mul_of_pos_right (Nat.mul_self_lt_mul_self bound) (show 0<2^t by positivity)
  refine ⟨d,dec,pd,up,bound,(Nat.mul_lt_mul_left bp).mp ?_⟩
  nlinarith only [l,v]

/-- Strip the two outer ones and the one central bit of a half-word.
All intermediate zeros are kept. -/
private lemma strip {w v e : ℕ} (hv : v<2^w) (he : e ≤ 1) :
    Nat.ofDigits 2 (Nat.digitsAppend 2 (w+3) (3+4*v+4*2^w*e)).reverse =
       6*2^w+2*Nat.ofDigits 2 (Nat.digitsAppend 2 w v).reverse+e := by
  let a := Nat.digitsAppend 2 w v
  let u := 3+4*v+4*2^w*e
  have len : a.length=w := Nat.length_digitsAppend (by decide : 1<2) w hv
  have val : Nat.ofDigits 2 a=v := by
    unfold a
    rw [Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]
  have hu : u<2^(w+3) := by
    unfold u
    rw [pow_add]
    have := Nat.mul_le_mul_left (4*2^w) he
    omega
  have two : Nat.ofDigits 2 [1,1]=3 := by decide
  have word : Nat.digitsAppend 2 (w+3) u=[1,1]++(a++[e]) := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1<2)
    · simp [Nat.length_digitsAppend (by decide : 1<2) _ hu,len]
    · exact fun i hi => Nat.lt_of_mem_digitsAppend (by decide) _ _ hi
    · intro i h
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with (rfl|rfl)|h|rfl
      · decide
      · decide
      · exact Nat.lt_of_mem_digitsAppend (by decide) _ _ h
      · omega
    · rw [Nat.ofDigits_append,Nat.ofDigits_append,two,Nat.ofDigits_singleton,len,val]
      rw [Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]
      change u=3+2^2*(v+2^w*e)
      unfold u
      ring
  change Nat.ofDigits 2 (Nat.digitsAppend 2 (w+3) u).reverse=6*2^w+2*Nat.ofDigits 2 a.reverse+e
  rw [word,List.reverse_append,List.reverse_append,List.reverse_singleton,
    show [1,1].reverse=([1,1]:List ℕ) by decide,Nat.ofDigits_append,
    Nat.ofDigits_append,Nat.ofDigits_singleton,two,List.length_append,List.length_reverse,len]
  change e+2^1*Nat.ofDigits 2 a.reverse+2^(1+w)*3=_
  rw [pow_add]
  ring

private lemma offset_digits {t w d X B : ℕ}
    (be : B=8*2^w) (sq : X=3*(3^t)*(3^t)) (split : 3^t=4*2^w+d)
    (last : X%4=3) (pd : 0 < d) (up : 24*d < B) (big : B*2^t < d*d)
    (folded : X%B+B*Nat.ofDigits 2 (Nat.digitsAppend 2 (w+3) (X%B)).reverse=X) :
    ∃ q v e : ℕ, 3*2^t ≤ q ∧ 8*q < d ∧ v < 2^w ∧ e ≤ 1 ∧
      3*d*d = B*q+(3+4*v+4*2^w*e) ∧
      3*d+q=2*Nat.ofDigits 2 (Nat.digitsAppend 2 w v).reverse+e := by
  have bp : 0<B := by omega
  let q := 3*d*d/B
  let u := 3*d*d%B
  have eu : u+B*q=3*d*d := Nat.mod_add_div _ _
  have ul : u < B := Nat.mod_lt _ bp
  have low : 3*2^t ≤ q := (Nat.le_div_iff_mul_le bp).mpr (by nlinarith only [big])
  have high : 8*q < d := by
    apply (Nat.mul_lt_mul_left bp).mp
    have a := Nat.mul_lt_mul_of_pos_right up pd
    nlinarith only [a,eu,Nat.zero_le u]
  have row : X=u+B*(6*2^w+3*d+q) := by
    calc
      X = 3*d*d+B*(6*2^w+3*d) := by rw [sq,split,be]; ring
      _ = _ := by rw [←eu];ring
  have xu : X%B=u := by rw [row,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ul]
  have same : u%4=3 := by
    rw [←xu,Nat.mod_mod_of_dvd _ (show 4 ∣ B from ⟨2*2^w,by rw [be]; ring⟩)]
    exact last
  let v := (u/4)%2^w
  let e := (u/4)/2^w
  have vl : v < 2^w := Nat.mod_lt _ (by positivity)
  have uv : v+2^w*e=u/4 := Nat.mod_add_div _ _
  have eq : u=3+4*v+4*2^w*e := by
    have r := Nat.mod_add_div u 4
    rw [same,←uv] at r
    rw [←r]
    ring
  have el : e ≤ 1 := by
    suffices u/4/2^w < 2 by unfold e; omega
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.div_lt_iff_lt_mul (by decide)]
    omega
  have mirror : Nat.ofDigits 2 (Nat.digitsAppend 2 (w+3) u).reverse=6*2^w+3*d+q := by
    rw [xu] at folded
    exact Nat.eq_of_mul_eq_mul_left bp (Nat.add_left_cancel (folded.trans row))
  rw [eq,strip vl el] at mirror
  exact ⟨q,v,e,low,high,vl,el,by rw [←eq];omega,by omega⟩

/-- A counterexample is forced into one of two narrow carry ranges.
The half length is w+3. After removing the two fixed outer bits, e is
the central bit and v is the remaining w-bit word, padded if necessary. -/
theorem carry_obstruction {t m : ℕ} (ht : 100 ≤ t)
    (len : (Nat.digits 2 (3^(2*t+1))).length=2*m)
    (dv : let x := 3^(2*t+1)
          3^(t+1) ∣ x%2^m+2^m*Nat.ofDigits 2 (Nat.digitsAppend 2 m (x%2^m)).reverse) :
    ∃ w d q v e : ℕ, m=w+3 ∧ 3^t=4*2^w+d ∧ 0 < d ∧ 24*d<8*2^w ∧
      8*2^w < 50*t*d ∧ 3*2^t ≤ q ∧ 8*q < d ∧ v < 2^w ∧ e ≤ 1 ∧
      3*d*d = 8*2^w*q+(3+4*v+4*2^w*e) ∧
      3*d+q=2*Nat.ofDigits 2 (Nat.digitsAppend 2 w v).reverse+e := by
  let X := 3^(2*t+1)
  have pal := (palindrome_of_dvd t m len dv).symm
  have eq := (fold_dvd_iff t m len).mp dv
  have sq : X=3*(3^t)*(3^t) := by
    unfold X
    rw [←pow_succ',←pow_add,show t+1+t=2*t+1 by omega]
  have lim : X < 2^m*2^m := by
    rw [←pow_add,←two_mul,←len]
    exact Nat.lt_base_pow_length_digits (by decide)
  have size : 3 ≤ m := by
    by_contra! e
    have a := Nat.pow_le_pow_right (by decide : 0<2) (show m≤2 by omega)
    have l := Nat.mul_le_mul a a
    have u : 3^3 ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨w,hw⟩ : ∃ w, m=w+3 := ⟨m-3,by omega⟩
  subst m
  have be : 8*2^w=2^(w+3) := by rw [pow_add];ring
  have last : X%4=3 := by
    have h : X%8=3 := (tails (k:=0) (u:=0) (t:=t)).mpr (by rw [pow_zero]; omega)
    omega
  obtain ⟨near,far,away⟩ := prefix_gap (t:=t) (X:=X) (by omega) rfl be len pal
  rw [←be] at lim
  obtain ⟨d,dec,pd,up,bd,big⟩ := offset (D:=4*2^w) ht (by ring) sq lim near far away
  have f : X%(8*2^w)+8*2^w*Nat.ofDigits 2 (Nat.digitsAppend 2 (w+3) (X%(8*2^w))).reverse=X := by
    rw [be]
    exact eq
  obtain ⟨q,v,e,hq⟩ := offset_digits rfl sq dec last pd up big f
  exact ⟨w,d,q,v,e,rfl,dec,pd,up,bd,hq⟩

/-- Two zero middle bits. The square remainder is in the lower half. -/
def H1 : Prop := ∀ t w d q v : ℕ, 262176 ≤ t →
  (∀ k : ℕ, 2^k ≤ t →
    let x := 3^(2*t+1)
    let s := k+3
    2^s ≤ x ∧ x/2^((Nat.digits 2 (x/2^s)).length) =
      Nat.ofDigits 2 (Nat.digitsAppend 2 s (x%2^s)).reverse) →
  3^t=4*2^w+d → 0 < d → 24*d < 8*2^w → 8*2^w < 50*t*d →
  3*2^t ≤ q → 8*q < d → v < 2^w →
  3*d*d=8*2^w*q+(3+4*v) →
  3*d+q ≠ 2*Nat.ofDigits 2 (Nat.digitsAppend 2 w v).reverse

/-- Two unit middle bits. The square remainder is in the upper half. -/
def H2 : Prop := ∀ t w d q v : ℕ, 262176 ≤ t →
  (∀ k : ℕ, 2^k ≤ t →
    let x := 3^(2*t+1)
    let s := k+3
    2^s ≤ x ∧ x/2^((Nat.digits 2 (x/2^s)).length) =
      Nat.ofDigits 2 (Nat.digitsAppend 2 s (x%2^s)).reverse) →
  3^t=4*2^w+d → 0 < d → 24*d < 8*2^w → 8*2^w < 50*t*d →
  3*2^t ≤ q → 8*q < d → v < 2^w →
  3*d*d=8*2^w*q+(3+4*v+4*2^w) →
  3*d+q ≠ 2*Nat.ofDigits 2 (Nat.digitsAppend 2 w v).reverse+1

theorem main : H1 → H2 → OMA.R_oeis_a391251_R3_H2_R1_H1_R1.H1 := by
  intro zero one t ht x tests m u h len dv
  obtain ⟨w,d,q,v,e,_,base,pd,up,bd,ql,qh,vl,ee,low,high⟩ :=
    carry_obstruction (t:=t) (m:=m) (by omega) len dv
  rcases show e=0 ∨ e=1 by omega with rfl|rfl
  · rw [Nat.mul_zero,Nat.add_zero] at low
    rw [Nat.add_zero] at high
    exact zero t w d q v ht tests base pd up bd ql qh vl low high
  · rw [Nat.mul_one] at low
    exact one t w d q v ht tests base pd up bd ql qh vl low high

end OMA.R_oeis_a391251_R3_H2_R1_H1_R1_H1_R1
