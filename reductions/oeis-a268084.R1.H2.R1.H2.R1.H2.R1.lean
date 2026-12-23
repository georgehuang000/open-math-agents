import OMAReductions.R_oeis_a268084_R1_H2_R1_H2_R1

/-!
# Odd switches in binary abelian-square catalogues

Credit: @georgehuang000 (AI-assisted).
The setting and sign inequalities are from @LRC07's parent reduction,
building on the one-way sign observation of @jaykobdetar. A centrally
concentrated switch is impossible. The two remaining questions concern
profiles with one and with two nonconstant flanks. For every fixed
first missing width a, each search is now finite, with explicit cutoffs.
-/

namespace OMA.R_oeis_a268084_R1_H2_R1_H2_R1_H2_R1

/-- Expand symmetrically from column c until the vertical span reaches
2y. The two endpoint columns then contain ordinates exactly 2y apart. -/
private lemma reach {h : ℕ → ℕ} {c m y : ℕ} (hm : Monotone h) (mc : m ≤ c)
    (full : h (c-m)+2*y ≤ h (c+m+1)) :
    ∃ x ≤ m, (∀ u, h (c-u)+2*y ≤ h (c+u+1) → x ≤ u) ∧
      ∃ j, h (c-x) ≤ j ∧ j ≤ h (c-x+1) ∧ h (c+x) ≤ j+2*y ∧ j+2*y ≤ h (c+x+1) := by
  classical
  have ex : ∃ u, h (c-u)+2*y ≤ h (c+u+1) := ⟨m,full⟩
  let x := Nat.find ex
  have xm : x ≤ m := Nat.find_min' ex full
  have big : h (c-x)+2*y ≤ h (c+x+1) := Nat.find_spec ex
  refine ⟨x,xm,fun _ e => Nat.find_min' ex e,?_⟩
  by_cases z : x=0
  · simp only [z,Nat.sub_zero,Nat.add_zero] at big ⊢
    exact ⟨h c,le_rfl,hm (Nat.le_succ _),by omega,big⟩
  have sm : h (c-x+1)+2*y > h (c+x) := by
    have e := Nat.find_min ex (show x-1 < x by omega)
    rw [show c-(x-1)=c-x+1 by omega, show c+(x-1)+1=c+x by omega] at e
    exact lt_of_not_ge e
  have lo : h (c-x) ≤ h (c-x+1) := hm (Nat.le_succ (c-x))
  have hi : h (c+x) ≤ h (c+x+1) := hm (Nat.le_succ (c+x))
  by_cases t : h (c+x) ≤ h (c-x)+2*y
  · exact ⟨h (c-x),le_rfl,lo,t,big⟩
  exact ⟨h (c+x)-2*y,by omega,by omega,by omega,by omega⟩

/-- Put c=z+a, with the two singleton columns at z and z+2a.
Write L and U for the rises on the two sides of the central column.
Every positive y in [max(L,U), 2b+1-max(L,U)] reached by expanding
the endpoints has a witness. It lies strictly inside a when y≤b and
strictly outside a otherwise. -/
theorem central_band {h : ℕ → ℕ} {T : Set (ℕ × ℕ)} {r a z b m y : ℕ}
    (hm : Monotone h) (incl : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
      h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
      h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T)
    (ha : 0 < a) (zl : h z = h (z+1)) (zr : h (z+2*a) = h (z+2*a+1))
    (odd : h (z+2*a) = h z+2*b+1) (mc : m ≤ z+a) (mr : z+a+m ≤ r)
    (hy : 0 < y) (L : h (z+a) ≤ h z+y) (U : h (z+2*a) ≤ h (z+a+1)+y)
    (L' : h (z+a)+y ≤ h (z+2*a)) (U' : h z+y ≤ h (z+a+1))
    (full : h (z+a-m)+2*y ≤ h (z+a+m+1)) :
    ∃ x ≤ m, (x,y) ∈ T ∧ (y ≤ b → x<a) ∧ (b<y → a<x) := by
  obtain ⟨x,xm,least,j,jl,ju,kl,ku⟩ := reach hm mc full
  have low : y ≤ b → x<a := by
    intro yb
    have q := least (a-1) (by
      rw [show z+a-(a-1)=z+1 by omega,show z+a+(a-1)+1=z+2*a by omega]
      omega)
    omega
  have high : b<y → a<x := by
    intro by'
    by_contra! xa
    have := hm (show z ≤ z+a-x by omega)
    have := hm (show z+a+x+1 ≤ z+2*a+1 by omega)
    omega
  have mid : h (z+a) ≤ j+y ∧ j+y ≤ h (z+a+1) := by
    rcases le_or_gt y b with e|e
    · have := low e
      have := hm (show z ≤ z+a-x by omega)
      have := hm (show z+a+x+1 ≤ z+2*a by omega)
      omega
    · have := high e
      have := hm (show z+a-x+1 ≤ z by omega)
      have := hm (show z+2*a ≤ z+a+x by omega)
      omega
  refine ⟨x,xm,?_,low,high⟩
  refine incl (z+a-x) j x y (by omega) (by omega) jl ju ?_ ?_ ?_ ?_
  · rw [show z+a-x+x=z+a by omega]; exact mid.1
  · rw [show z+a-x+x=z+a by omega]; exact mid.2
  · rw [show z+a-x+2*x=z+a+x by omega]; exact kl
  · rw [show z+a-x+2*x=z+a+x by omega]; exact ku

/-- Charge three disjoint parts of the catalogue to a single interval.
The first part is vertical, the second below the first missing horizontal
displacement, and the last above it. -/
private lemma catalogue {T : Set (ℕ × ℕ)} {k a b w v : ℕ}
    (fin : T.Finite) (count : T.ncard=k) (ha : 0<a)
    (vertical : ∀ y, 0<y → y≤w → (0,y) ∈ T)
    (before : ∀ x, 0<x → x<a → ∃ y, (x,y) ∈ T)
    (after : ∀ y, b<y → y≤b+v → ∃ x, a<x ∧ (x,y) ∈ T) :
    w+(a-1)+v ≤ k := by
  let tag : ℕ × ℕ → ℕ := fun p =>
    if p.1=0 then p.2 else if p.1<a then w+p.1 else w+(a-1)+(p.2-b)
  have all : Set.Icc 1 (w+(a-1)+v) ⊆ tag '' T := by
    rintro n ⟨hn,hn'⟩
    by_cases u : n ≤ w
    · exact ⟨(0,n),vertical n hn u,rfl⟩
    by_cases r : n ≤ w+(a-1)
    · obtain ⟨y,hy⟩ := before (n-w) (by omega) (by omega)
      exact ⟨(n-w,y),hy,by
        simp only [tag,if_neg (by omega : ¬n-w=0),if_pos (by omega : n-w<a)]
        omega⟩
    obtain ⟨x,hx,z⟩ := after (b+(n-(w+(a-1)))) (by omega) (by omega)
    exact ⟨(x,_),z,by
      simp only [tag,if_neg (by omega : ¬x=0),if_neg (by omega : ¬x<a)]
      omega⟩
  have bound := Set.ncard_le_ncard all (fin.image _)
  have endBound := bound.trans (Set.ncard_image_le fin)
  rw [count] at endBound
  simpa using endBound

/-- On a short side, taking the inequality at zero suffices. If the
near arm is flat the side must be short. -/
private lemma short_side {h : ℕ → ℕ} {z a b : ℕ}
    (hm : Monotone h) (ha : 0<a) (height : h (z+2*a) ≤ h z+2*b+1)
    (before : ∀ i, i < z → 2*h (i+a+1) < h i+h (i+2*a)) :
    (h (z+a)=h z → z<a) ∧ (z<a → h z ≤ h 0+2*b) := by
  constructor
  · intro flat
    by_contra! big
    have u := before (z-a) (by omega)
    rw [show z-a+a+1=z+1 by omega,show z-a+2*a=z+a by omega] at u
    have := hm (show z-a ≤ z by omega)
    have := hm (show z ≤ z+1 by omega)
    omega
  · intro small
    by_cases e : z=0
    · rw [e]; omega
    have t := before 0 (by omega)
    have := hm (show z ≤ 0+a+1 by omega)
    have := hm (show 0+2*a ≤ z+2*a by omega)
    omega

/-- Sample backwards at horizontal spacing a. Every full step uses up
at least one unit of the remaining rise budget. -/
theorem side_limit {h : ℕ → ℕ} {z a b : ℕ}
    (hm : Monotone h) (ha : 0<a) (near : h (z+a) ≤ h z+b)
    (height : h (z+2*a) ≤ h z+2*b+1)
    (before : ∀ i, i < z → 2*h (i+a+1) < h i+h (i+2*a)) :
    z < (b+1)*a ∧ 2*h z+b ≤ 2*h 0+b*b+6 := by
  induction b generalizing z with
  | zero =>
    obtain ⟨short,cap⟩ := short_side (b:=0) hm ha height before
    have := hm (show z ≤ z+a by omega)
    have e := short (by omega)
    have := cap e
    simpa using And.intro e (show 2*h z ≤ 2*h 0+6 by omega)
  | succ b ih =>
    by_cases small : z<a
    · have := (short_side hm ha height before).2 small
      have w := Nat.le_mul_of_pos_left a (show 0 < b.succ+1 by omega)
      refine ⟨small.trans_le w,?_⟩
      have pol : 5*(b+1) ≤ (b+1)*(b+1)+6 := by
        rcases le_or_gt b 1 with h|h
        · nlinarith
        · nlinarith
      omega
    · have t := before (z-a) (by omega)
      rw [show z-a+a+1=z+1 by omega,show z-a+2*a=z+a by omega] at t
      have := hm (show z ≤ z+1 by omega)
      have eg : h z ≤ h (z-a)+b := by omega
      obtain ⟨idx,val⟩ := ih (z:=z-a) (by rwa [Nat.sub_add_cancel (le_of_not_gt small)])
        (by rw [show z-a+2*a=z+a by omega]; omega) (fun i hi => before i (by omega))
      constructor
      · rw [Nat.succ_mul]; omega
      · rw [show (b+1)*(b+1)=b*b+2*b+1 by ring]
        omega

/-- Moving back a-1 columns, rather than a columns, still reduces the
available rise by one. The n full steps force triangular growth. -/
theorem rising_blocks {h : ℕ → ℕ} {z a : ℕ}
    (hm : Monotone h) (ha : 2 ≤ a)
    (before : ∀ i, i < z → 2*h (i+a+1) < h i+h (i+2*a)) :
    ∃ n : ℕ, z ≤ (n+1)*(a-1) ∧ h (z+1)+n ≤ h (z+a) ∧
      2*h 0+n*n ≤ 2*h (z+1)+n := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases sm : z < a
    · have t := hm (show z+1 ≤ z+a by omega)
      have u := hm (show 0 ≤ z+1 by omega)
      exact ⟨0, by simp; omega, by omega, by omega⟩
    let v := z-a+1
    have vz : v < z := by unfold v; omega
    obtain ⟨n,idx,near,rise⟩ := ih v vz (fun i e => before i (e.trans vz))
    have col : v+a=z+1 := by unfold v;omega
    rw [col] at near
    have t := before (z-a) (by omega)
    rw [show z-a+a+1=z+1 by omega,show z-a+2*a=z+a by omega] at t
    have low := hm (show z-a ≤ v+1 by unfold v;omega)
    refine ⟨n+1,?_,by omega,?_⟩
    · rw [Nat.succ_mul]
      unfold v at idx
      omega
    · rw [show (n+1)*(n+1)=n*n+2*n+1 by ring]
      omega

/-- An upper bound on horizontal length for each fixed missing width.
One flat flank gives a stronger bound. -/
theorem width_of_rises {a z u b r s L M n m : ℕ}
    (ha : 2 ≤ a) (len : z+2*a+u=r) (sr : s ≤ r)
    (left : z ≤ (n+1)*(a-1)) (right : u ≤ (m+1)*(a-1))
    (p : n*n ≤ 2*L+n) (q : m*m ≤ 2*M+m)
    (nb : n ≤ b) (mb : m ≤ b) (rise : L+2*b+1+M=s) :
    r+3*a ≤ 4*a*a+1 ∧ (n=0 ∨ m=0 → r ≤ 2*a*a) := by
  have eq : a-1+1=a := by omega
  have total : r+(n+m+2) ≤ a*(n+m+4) := by
    calc
      r+(n+m+2) ≤ ((n+1)*(a-1)+2*a+(m+1)*(a-1))+(n+m+2) := by omega
      _ = (a-1+1)*(n+m+4) := by
        have h := congrArg (fun x => 2*x) eq
        nlinarith only [h]
      _ = _ := by rw [eq]
  constructor
  · have lim : n+m+3 ≤ 4*a := by
      by_contra! bad
      have h := Nat.mul_le_mul_right (n+m+4) (show 4*a ≤ n+m+2 by omega)
      have sq : 2*n*m ≤ n*n+m*m := by nlinarith [Nat.zero_le n, sq_nonneg ((n:ℤ)-m)]
      nlinarith only [h,sq,total,nb,mb,p,q,rise,sr]
    have mul := Nat.mul_le_mul_right (a-1) (show n+m+2+1 ≤ 4*a by omega)
    have he : 4*a*(a-1)+4*a=4*a*a := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,eq]
    rw [Nat.succ_mul,add_mul,add_mul] at mul
    rw [Nat.succ_mul (n) (a-1)] at left
    rw [Nat.succ_mul (m) (a-1)] at right
    omega
  · intro e
    have lim : n+m+2 ≤ 2*a := by
      by_contra! bad
      have h := Nat.mul_le_mul_right (n+m+4) (show 2*a ≤ n+m+1 by omega)
      rcases e with hn|hm
      · subst n
        nlinarith only [h,total,mb,q,rise,sr,Nat.zero_le L]
      · subst m
        nlinarith only [h,total,nb,p,rise,sr,Nat.zero_le M]
    have mul := Nat.mul_le_mul_right (a-1) lim
    have he : 2*a*(a-1)+2*a=2*a*a := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,eq]
    have e : (n+m+2)*(a-1)=(n+1)*(a-1)+(m+1)*(a-1) := by ring
    omega

theorem switch_bounds {h : ℕ → ℕ} {z w a b r s : ℕ}
    (hm : Monotone h) (ha : 0 < a) (hs : 6 ≤ s) (len : z+2*a+w=r)
    (h0 : h 0=0) (he : h (r+1)=s)
    (zl : h z=h (z+1)) (zr : h (z+2*a)=h (z+2*a+1))
    (odd : h (z+2*a)=h z+2*b+1) (lo : h (z+a) ≤ h z+b) (hi : h z+b < h (z+a+1))
    (before : ∀ i, i < z → 2*h (i+a+1) < h i+h (i+2*a))
    (after : ∀ i, z < i → i+2*a ≤ r → h (i+1)+h (i+2*a+1) < 2*h (i+a)) :
    0 < b ∧ z < (b+1)*a ∧ w < (b+1)*a ∧ s≤b*(b+1)+7 ∧
    (h (z+a)=h z → z < a ∧ h z ≤ 2*b) ∧
    (h (z+a+1)=h (z+2*a) → w < a ∧ s ≤ h (z+2*a)+2*b) ∧
    (2 ≤ a → s ≤ r → r+3*a ≤ 4*a*a+1 ∧
      (h (z+a)=h z ∨ h (z+a+1)=h (z+2*a) → r ≤ 2*a*a)) := by
  let g := fun i => s - h (r+1-i)
  have bound : ∀ i ≤ r+1, h i ≤ s := fun i e => (hm e).trans_eq he
  have gm : Monotone g := fun _ _ e => Nat.sub_le_sub_left
    (hm (Nat.sub_le_sub_left e _)) _
  have g0 : g 0=0 := by simp [g,he]
  have gw : g w=s-h (z+2*a) := by
    unfold g
    rw [show r+1-w=z+2*a+1 by omega,zr]
  have gn : g (w+a)=s-h (z+a+1) := by
    unfold g
    rw [show r+1-(w+a)=z+a+1 by omega]
  have gf : g (w+2*a)=s-h z := by
    unfold g
    rw [show r+1-(w+2*a)=z+1 by omega,zl]
  have last := bound (z+2*a) (by omega)
  have height : g (w+2*a) = g w+2*b+1 := by rw [gw,gf]; omega
  have near : g (w+a) ≤ g w+b := by rw [gn,gw]; omega
  have rev : ∀ i, i < w → 2*g (i+a+1) < g i+g (i+2*a) := by
    intro i iw
    let j := r-i-2*a
    have t := after j (by unfold j;omega) (by unfold j;omega)
    unfold g
    rw [show r+1-(i+a+1)=j+a by unfold j; omega,
        show r+1-i=j+2*a+1 by unfold j; omega,
        show r+1-(i+2*a)=j+1 by unfold j; omega]
    have := bound (j+2*a+1) (by unfold j;omega)
    have := bound (j+a) (by unfold j;omega)
    have := bound (j+1) (by unfold j;omega)
    omega
  obtain ⟨il,hl⟩ := side_limit hm ha lo odd.le before
  obtain ⟨ir,hr⟩ := side_limit gm ha near height.le rev
  have fl : h (z+a)=h z → z < a ∧ h z ≤ 2*b := by
    intro eq
    obtain ⟨short,e⟩ := short_side (b:=b) hm ha odd.le before
    have := e (short eq)
    exact ⟨short eq,by omega⟩
  have fr : h (z+a+1)=h (z+2*a) → w < a ∧ s ≤ h (z+2*a)+2*b := by
    intro eq
    obtain ⟨short,e⟩ := short_side (b:=b) gm ha height.le rev
    have se := short (by rw [gn,gw,eq])
    have := e se
    omega
  have pb : 0 < b := by
    by_contra! e
    have := hm (show z ≤ z+a by omega)
    have := hm (show z+a+1 ≤ z+2*a by omega)
    have := fl (by omega)
    have := fr (by omega)
    omega
  refine ⟨pb,il,ir,?_,fl,fr,?_⟩
  · rw [Nat.mul_add,Nat.mul_one]
    omega
  intro a2 sr
  obtain ⟨n,left,p,v⟩ := rising_blocks hm a2 before
  obtain ⟨m,right,q,t⟩ := rising_blocks gm a2 rev
  have gl : g w=g (w+1) := by
    rw [gw]
    unfold g
    rw [show r+1-(w+1)=z+2*a by omega]
  have stay : h z+2*b+1+g w=s := by omega
  have limits := width_of_rises a2 len sr left right
    (L:=h z) (M:=g w) (b:=b) (by omega) (by omega) (by omega) (by omega) stay
  refine ⟨limits.1,fun edge => limits.2 ?_⟩
  rcases edge with e|e
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- All y from b+1 to b+v fit on the far side. These cost v labels
in addition to the first a-1 horizontal displacements and w vertical
labels. Only the lower and upper ends of the band need to be checked. -/
theorem band_cost {h : ℕ → ℕ} {T : Set (ℕ × ℕ)} {r k a z b m w v : ℕ}
    (hm : Monotone h) (incl : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
      h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
      h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T)
    (fin : T.Finite) (count : T.ncard=k) (ha : 0 < a)
    (all : ∀ x, 0 < x → x < a → ∃ y, (x,y) ∈ T)
    (zl : h z = h (z+1)) (zr : h (z+2*a) = h (z+2*a+1))
    (odd : h (z+2*a) = h z+2*b+1) (mc : m ≤ z+a) (mr : z+a+m ≤ r)
    (_lo : h (z+a) ≤ h z+b) (hi : h z+b < h (z+a+1))
    (pure : h (z+a)+2*w ≤ h (z+a+1))
    (left : h (z+a)+(b+v) ≤ h (z+2*a))
    (right : h z+(b+v) ≤ h (z+a+1))
    (full : h (z+a-m)+2*(b+v) ≤ h (z+a+m+1)) :
    w+(a-1)+v ≤ k := by
  refine catalogue (b:=b) fin count ha ?_ all ?_
  · intro y hy hy'
    refine incl (z+a) (h (z+a)) 0 y (by omega) (by omega) le_rfl ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [Nat.mul_zero,Nat.add_zero]) <;> omega
  · intro y by' yv
    obtain ⟨x,_,hit,_,e⟩ := central_band (b:=b) (m:=m) hm incl ha zl zr odd mc mr
      (show 0 < y by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨x,e by',hit⟩

/-- A central run that contains the entire odd rise cannot occur
in a critical catalogue. No assumptions on the four trimmings, the
vertical projection or the stretch budget are used. -/
theorem not_concentrated {h : ℕ → ℕ} {T : Set (ℕ × ℕ)} {r k a z b s u : ℕ}
    (hm : Monotone h) (incl : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
      h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
      h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T)
    (fin : T.Finite) (count : T.ncard=k) (ha : 0 < a)
    (all : ∀ x, 0 < x → x < a → ∃ y, (x,y) ∈ T)
    (zl : h z = h (z+1)) (zr : h (z+2*a) = h (z+2*a+1))
    (odd : h (z+2*a) = h z+2*b+1) (pb : 0 < b)
    (len : z+2*a+u=r) (n : r+s=4*k+3) (h0 : h 0=0) (he : h (r+1)=s)
    (sl : h (z+a)=h z → z < a ∧ h z ≤ 2*b)
    (sr : h (z+a+1)=h (z+2*a) → u < a ∧ s ≤ h (z+2*a)+2*b) :
    h z < h (z+a) ∨ h (z+a+1) < h (z+2*a) := by
  by_contra! bad
  have sameL := (hm (show z ≤ z+a by omega)).antisymm bad.1
  have sameR := (hm (show z+a+1 ≤ z+2*a by omega)).antisymm bad.2
  obtain ⟨zlt,al⟩ := sl sameL.symm
  obtain ⟨ult,ar⟩ := sr sameR
  let m := min z u+a
  have mc : m ≤ z+a := by unfold m; omega
  have mr : z+a+m ≤ r := by unfold m; omega
  have lo : h (z+a) ≤ h z+b := by omega
  have hi : h z+b < h (z+a+1) := by omega
  have pure : h (z+a)+2*b ≤ h (z+a+1) := by omega
  have l := hm (show z+a-m ≤ z by unfold m;omega)
  have e := hm (show z+2*a ≤ z+a+m+1 by unfold m;omega)
  have first := band_cost (w:=b) (v:=0) hm incl fin count ha all zl zr odd mc mr lo hi
    pure (by omega) (by omega) (by omega)
  let v := k+1-(b+(a-1))
  have small : v ≤ b+1 := by unfold v;omega
  have full : h (z+a-m)+2*(b+v) ≤ h (z+a+m+1) := by
    rcases lt_trichotomy z u with q|q|q
    · rw [show z+a-m=0 by unfold m; omega]
      unfold v
      omega
    · rw [show z+a-m=0 by unfold m; omega,show z+a+m+1=r+1 by unfold m; omega]
      unfold v
      omega
    · rw [show z+a+m+1=r+1 by unfold m; omega]
      unfold v
      omega
  have := band_cost (w:=b) (v:=v) hm incl fin count ha all zl zr odd mc mr lo hi
    pure (by omega) (by omega) full
  unfold v at this
  omega

/-- Move both singleton endpoints inward until the first change of
height. The resulting square has positive horizontal displacement,
including when the original band also contains a vertical witness. -/
theorem inner_mixed {h : ℕ → ℕ} {T : Set (ℕ × ℕ)} {r a z b : ℕ}
    (hm : Monotone h) (incl : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
      h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
      h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T)
    (ha : 0 < a) (len : z+2*a ≤ r)
    (zl : h z = h (z+1)) (zr : h (z+2*a) = h (z+2*a+1))
    (odd : h (z+2*a) = h z+2*b+1)
    (lo : h (z+a) ≤ h z+b) (hi : h z+b < h (z+a+1))
    (active : h z < h (z+a) ∨ h (z+a+1) < h (z+2*a)) :
    ∃ x, 0 < x ∧ x < a ∧ (x,b) ∈ T := by
  classical
  let changeAt := fun j => h z < h (z+j+1) ∨ h (z+2*a-j) < h (z+2*a)
  have atEnd : changeAt (a-1) := by
    unfold changeAt
    rwa [show z+(a-1)+1=z+a by omega,show z+2*a-(a-1)=z+a+1 by omega]
  have ex := (show ∃ j, changeAt j from ⟨a-1,atEnd⟩)
  let m := Nat.find ex
  have small : m ≤ a-1 := Nat.find_min' ex atEnd
  have atM : changeAt m := Nat.find_spec ex
  unfold changeAt at atM
  have pos : 0 < m := by
    by_contra! e
    rw [show m=0 from Nat.eq_zero_of_le_zero e,Nat.add_zero,Nat.sub_zero] at atM
    omega
  have last : ¬ changeAt (m-1) := Nat.find_min ex (show m-1 < m by omega)
  unfold changeAt at last
  rw [show z+(m-1)+1=z+m by omega,show z+2*a-(m-1)=z+2*a-m+1 by omega] at last
  have left := hm (show z ≤ z+m by omega)
  have right := hm (show z+2*a-m+1 ≤ z+2*a+1 by omega)
  have one : ∃ j, h (z+m) ≤ j ∧ j ≤ h (z+m+1) ∧
      h (z+a) ≤ j+b ∧ j+b ≤ h (z+a+1) ∧
      h (z+2*a-m) ≤ j+2*b ∧ j+2*b ≤ h (z+2*a-m+1) := by
    rcases atM with l|r
    · have := hm (show z+2*a-m ≤ z+2*a by omega)
      exact ⟨h z+1,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · have := hm (show z ≤ z+m+1 by omega)
      exact ⟨h z,by omega,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨j,jl,ju,ml,mu,kl,ku⟩ := one
  refine ⟨a-m,by omega,by omega,?_⟩
  apply incl (z+m) j (a-m) b (by omega) (by omega) jl ju
  · rwa [show z+m+(a-m)=z+a by omega]
  · rwa [show z+m+(a-m)=z+a by omega]
  · rwa [show z+m+2*(a-m)=z+2*a-m by omega]
  · rwa [show z+m+2*(a-m)=z+2*a-m by omega]

/-- The two strict regions cannot be long when a=2. The only
remaining shape would already supply four different types. -/
private lemma exclude_two {h : ℕ → ℕ} {T : Set (ℕ × ℕ)} {k r s z : ℕ}
    (hm : Monotone h) (incl : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
      h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
      h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T)
    (fin : T.Finite) (count : T.ncard=k)
    (hs : 6 ≤ s) (sr : s ≤ r) (n : r+s=4*k+3) (h0 : h 0=0) (endpt : h (r+1)=s)
    (len : z+4 ≤ r) (zl : h z=h (z+1)) (zr : h (z+4)=h (z+4+1))
    (odd : (h z+h (z+4))%2=1)
    (before : ∀ i, i < z → 2*h (i+2+1) < h i+h (i+4))
    (after : ∀ i, z < i → i+4 ≤ r → h (i+1)+h (i+4+1) < 2*h (i+2)) :
    False := by
  have l : z ≤ 2 := by
    by_contra! e
    have t := before (z-3) (by omega)
    rw [show z-3+2+1=z by omega,show z-3+4=z+1 by omega] at t
    have := hm (show z-3 ≤ z by omega)
    omega
  have u : r ≤ z+6 := by
    by_contra! e
    have t := after (z+3) (by omega) (by omega)
    rw [show z+3+1=z+4 by omega,show z+3+2=z+4+1 by omega] at t
    have := hm (show z+4 ≤ z+3+4+1 by omega)
    omega
  have rz : z=2 := by omega
  have rr : r=8 := by omega
  have rs : s=7 := by omega
  have rk : k=3 := by omega
  subst z r s
  rw [rk] at count
  have i0 := before 0 (by decide)
  have i1 := before 1 (by decide)
  have i3 := after 3 (by decide) (by decide)
  have i4 := after 4 (by decide) (by decide)
  change h 9=7 at endpt
  change h 6=h 7 at zr
  change (h 2+h 6)%2=1 at odd
  change 2*h 3 < h 0+h 4 at i0
  change 2*h 4 < h 1+h 5 at i1
  change h 4+h 8 < 2*h 5 at i3
  change h 5+h 9 < 2*h 6 at i4
  have b := hm (show 1 ≤ 2 by decide)
  have c := hm (show 6 ≤ 8 by decide)
  have d := hm (show 6 ≤ 9 by decide)
  change h 2=h 3 at zl
  have bal : h 3+(7-h 6) ≤ 1 := by omega
  have h3 : h 3=0 := by omega
  have h6 : h 6=7 := by omega
  have h4 : h 4 ≤ 2 := by omega
  have h5 : 5 ≤ h 5 := by omega
  have p : (1,0) ∈ T := by
    apply incl 1 0 1 0 <;> (try norm_num) <;> omega
  have q : (0,1) ∈ T := by
    apply incl 4 2 0 1 <;> (try norm_num) <;> omega
  have v : (1,3) ∈ T := by
    apply incl 3 0 1 3 <;> (try norm_num) <;> omega
  by_cases big : h 4+4 ≤ h 5
  · have w : (0,2) ∈ T := by apply incl 4 (h 4) 0 2 <;> (try norm_num) <;> omega
    have sub : ({(1,0),(0,1),(1,3),(0,2)} : Set (ℕ × ℕ)) ⊆ T := by
      intro t ht
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> assumption
    have e := (Set.ncard_le_ncard sub fin).trans_eq count
    simp at e
  · have w : (1,1) ∈ T := by apply incl 2 0 1 1 <;> (try norm_num) <;> omega
    have sub : ({(1,0),(0,1),(1,3),(1,1)} : Set (ℕ × ℕ)) ⊆ T := by
      intro t ht
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> assumption
    have e := (Set.ncard_le_ncard sub fin).trans_eq count
    simp at e

/-- Exactly one flank of the central column has a positive rise. -/
def H1 : Prop :=
  ∀ (k r s a z u b : ℕ) (h : ℕ → ℕ),
    let hit := fun i j x y : ℕ => 0 < x+y ∧ i+2*x ≤ r ∧ h i ≤ j ∧ j ≤ h (i+1) ∧
      h (i+x) ≤ j+y ∧ j+y ≤ h (i+x+1) ∧
      h (i+2*x) ≤ j+2*y ∧ j+2*y ≤ h (i+2*x+1)
    let W := {p : ℕ × ℕ | ∃ i j, hit i j p.1 p.2}
    let c := z+a
    let m := min c (r-c)
    6 ≤ s → s ≤ r → r+s=4*k+3 → h 0=0 → h (r+1)=s → Monotone h →
    3 ≤ a → a ≤ k → z+2*a+u=r → 0 < b → s ≤ b*(b+1)+7 →
    z < (b+1)*a → u < (b+1)*a →
    h z=h (z+1) → h (z+2*a)=h (z+2*a+1) → h (z+2*a)=h z+2*b+1 →
    h c ≤ h z+b → h z+b < h (c+1) →
    (∀ i, i < z → 2*h (i+a+1) < h i+h (i+2*a)) →
    (∀ i, z < i → i+2*a ≤ r → h (i+1)+h (i+2*a+1) < 2*h (i+a)) →
    (∀ x, 0 < x → x < a → ∃ y, (x,y) ∈ W) →
    (∃ x, 0 < x ∧ x < a ∧ (x,b) ∈ W) →
    (∀ w v, h c+2*w ≤ h (c+1) → h c+(b+v) ≤ h (z+2*a) →
      h z+(b+v) ≤ h (c+1) → h (c-m)+2*(b+v) ≤ h (c+m+1) → w+(a-1)+v ≤ k) →
    (∀ x y, (x,y) ∈ W → ∀ d ≤ 4, ∃ i j, hit i j x y ∧
      d ≤ i+j ∧ i+j+2*(x+y) ≤ d+(4*k-1)) →
    r ≤ 2*a*a →
    ((h c=h z ∧ h (c+1) < h (z+2*a) ∧ z < a ∧ h z ≤ 2*b) ∨
     (h z < h c ∧ h (c+1)=h (z+2*a) ∧ u < a ∧ s ≤ h (z+2*a)+2*b)) →
    k < W.ncard

/-- Both flanks of the central column have a positive rise. -/
def H2 : Prop :=
  ∀ (k r s a z u b : ℕ) (h : ℕ → ℕ),
    let hit := fun i j x y : ℕ => 0 < x+y ∧ i+2*x ≤ r ∧ h i ≤ j ∧ j ≤ h (i+1) ∧
      h (i+x) ≤ j+y ∧ j+y ≤ h (i+x+1) ∧
      h (i+2*x) ≤ j+2*y ∧ j+2*y ≤ h (i+2*x+1)
    let W := {p : ℕ × ℕ | ∃ i j, hit i j p.1 p.2}
    let c := z+a
    let m := min c (r-c)
    6 ≤ s → s ≤ r → r+s=4*k+3 → h 0=0 → h (r+1)=s → Monotone h →
    3 ≤ a → a ≤ k → z+2*a+u=r → 0 < b → s ≤ b*(b+1)+7 →
    z < (b+1)*a → u < (b+1)*a →
    h z=h (z+1) → h (z+2*a)=h (z+2*a+1) → h (z+2*a)=h z+2*b+1 →
    h c ≤ h z+b → h z+b < h (c+1) →
    (∀ i, i < z → 2*h (i+a+1) < h i+h (i+2*a)) →
    (∀ i, z < i → i+2*a ≤ r → h (i+1)+h (i+2*a+1) < 2*h (i+a)) →
    (∀ x, 0 < x → x < a → ∃ y, (x,y) ∈ W) →
    (∃ x, 0 < x ∧ x < a ∧ (x,b) ∈ W) →
    (∀ w v, h c+2*w ≤ h (c+1) → h c+(b+v) ≤ h (z+2*a) →
      h z+(b+v) ≤ h (c+1) → h (c-m)+2*(b+v) ≤ h (c+m+1) → w+(a-1)+v ≤ k) →
    (∀ x y, (x,y) ∈ W → ∀ d ≤ 4, ∃ i j, hit i j x y ∧
      d ≤ i+j ∧ i+j+2*(x+y) ≤ d+(4*k-1)) →
    r+3*a ≤ 4*a*a+1 →
    (h z < h c ∧ h (c+1) < h (z+2*a)) →
    k < W.ncard

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1_H2_R1_H2_R1.H2 := by
  intro one two k r s a z h T hit hs sr n h0 he hm _ _ fin count _ _ mem trim
    ha ak _ all _ _ za zl zr par left right before after
  let W := {p : ℕ × ℕ | ∃ i j, hit i j p.1 p.2}
  have eq : W=T := by
    ext p
    constructor
    · rintro ⟨i,j,entry⟩
      exact mem i j p.1 p.2 entry
    · intro hp
      obtain ⟨i,j,entry,_⟩ := trim p.1 p.2 hp 0 (by decide)
      exact ⟨i,j,entry⟩
  have incl : ∀ i j x y : ℕ, 0 < x+y → i+2*x ≤ r → h i ≤ j → j ≤ h (i+1) →
      h (i+x) ≤ j+y → j+y ≤ h (i+x+1) →
      h (i+2*x) ≤ j+2*y → j+2*y ≤ h (i+2*x+1) → (x,y) ∈ T :=
    fun i j x y A B C D E F G H => mem i j x y ⟨A,B,C,D,E,F,G,H⟩
  let b := (h (z+2*a)-h z)/2
  have mono := hm (show z ≤ z+2*a by omega)
  have odd : h (z+2*a)=h z+2*b+1 := by unfold b; omega
  have lo : h (z+a) ≤ h z+b := by omega
  have hi : h z+b < h (z+a+1) := by omega
  let u := r-(z+2*a)
  have len : z+2*a+u=r := by unfold u;omega
  obtain ⟨pb,zi,ui,sy,sl,su,wide⟩ := switch_bounds hm ha hs len h0 he zl zr odd lo hi before after
  have active := not_concentrated hm incl fin count ha all zl zr odd pb len n h0 he sl su
  obtain ⟨x,xp,xa,xb⟩ := inner_mixed hm incl ha za zl zr odd lo hi active
  have a3 : 3 ≤ a := by
    by_contra! small
    have aa : a=2 := by omega
    subst a
    exact exclude_two hm incl fin count hs sr n h0 he za zl zr par before after
  let m := min (z+a) (r-(z+a))
  have mc : m ≤ z+a := min_le_left _ _
  have mr : z+a+m ≤ r := by
    have hmr : m ≤ r-(z+a) := min_le_right _ _
    omega
  have budget := fun w v => band_cost (w:=w) (v:=v) hm incl fin count ha all zl zr odd
    mc mr lo hi
  have l : ∀ i, 0 < i → i < a → ∃ y, (i,y) ∈ W := by rw [eq];exact all
  have p : ∃ i, 0 < i ∧ i < a ∧ (i,b) ∈ W := ⟨x,xp,xa,by rwa [eq]⟩
  have tr : ∀ x y, (x,y) ∈ W → ∀ d ≤ 4, ∃ i j, hit i j x y ∧
      d ≤ i+j ∧ i+j+2*(x+y) ≤ d+(4*k-1) := by rw [eq];exact trim
  obtain ⟨limit,flat⟩ := wide (by omega) sr
  have more : k < W.ncard := by
    have first := one k r s a z u b h hs sr n h0 he hm a3 ak len pb sy zi ui
      zl zr odd lo hi before after l p budget tr
    by_cases el : h (z+a)=h z
    · exact first (flat (Or.inl el)) (Or.inl ⟨el,by omega,sl el⟩)
    by_cases er : h (z+a+1)=h (z+2*a)
    · exact first (flat (Or.inr er)) (Or.inr ⟨by omega,er,su er⟩)
    exact two k r s a z u b h hs sr n h0 he hm a3 ak len pb sy zi ui
      zl zr odd lo hi before after l p budget tr limit
      ⟨lt_of_le_of_ne (hm (by omega)) (Ne.symm el),lt_of_le_of_ne (hm (by omega)) er⟩
  rw [eq,count] at more
  exact (lt_irrefl _) more

end OMA.R_oeis_a268084_R1_H2_R1_H2_R1_H2_R1
