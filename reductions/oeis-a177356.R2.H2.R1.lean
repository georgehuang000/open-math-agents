import OMAReductions.R_oeis_a177356_R2

/-!
A177356.R2.H2. Coprime rows coalesce within a short gap.
At non-coprime rows retain at most floor(n/b) new starts.
The parent supplies the recurrence and its restart identity.

Related arguments in lefttosolve2/open-math-agents include Gallium71's
parent reduction (#198968), Killerbee437's coprime-offset lemma (#201262)
and the gcd-increase observation attributed there to maximredmond.
No priority is claimed for the coprime-row or gcd-increase arguments.
-/

namespace OMA.R_oeis_a177356_R2_H2_R1

open OMA.S_oeis_a177356
open Finset

/- The first obstruction. The steps from row a+1 up to row a+k
are injective. We count their image at the next non-coprime step. -/

private theorem small {b a y : ℕ} (hy : y < a) (k : ℕ) :
    rumorSeq b a y k < a + k := by
  cases k with
  | zero => exact hy
  | succ k =>
    rw [rumorSeq, Nat.add_comm a]
    exact Nat.mod_lt _ (by omega)

private theorem step_inj {b u v r : ℕ} (hc : Nat.Coprime b r) (hu : u < r)
    (hv : v < r) (he : (b * u) % r = (b * v) % r) : u = v :=
  (Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one he).eq_of_lt_of_lt hu hv

private theorem through {b a k : ℕ} (hc : ∀ r, a < r → r ≤ a + k → Nat.Coprime b r) {x y : ℕ}
    (hx : x < a) (hy : y < a) (he : rumorSeq b a x k = rumorSeq b a y k) : x = y := by
  induction k with
  | zero => exact he
  | succ k ih =>
    exact ih (fun r hr hr' => hc r hr (by omega))
      (step_inj (hc (k + 1 + a) (by omega) (by omega))
        (by have := small (b := b) hx k; omega)
        (by have := small (b := b) hy k; omega) he)

private theorem gap {b a k d : ℕ} (hc : ∀ r, a < r → r ≤ a + k → Nat.Coprime b r) (hd : 1 < d) (hd' : d ∣ b) :
    k + 1 ≤ d := by
  by_contra hl
  have h := Nat.mod_lt (a + k) (show 0 < d by omega)
  have ht := Nat.mod_add_div (a + k) d
  have he := Nat.eq_one_of_dvd_coprimes (hc (d * ((a + k) / d)) (by omega) (by omega))
    hd' (dvd_mul_right _ _)
  omega

private theorem missing {b a k y : ℕ} (ha : b ≤ a) (hb : 0 < b) (hk : 0 < k)
    (hc : ∀ r, a < r → r ≤ a + k → Nat.Coprime b r) (hy : y < a) : rumorSeq b a y k ≠ a + k - b := by
  cases k with
  | zero => omega
  | succ k =>
    let r := k + 1 + a
    have hr : b < r := by unfold r; omega
    have he : b * (r - 1) % r = r - b := by
      have hm : b * (r - 1) = (b - 1) * r + (r - b) := by
        have h1 := Nat.sub_add_cancel (show 1 ≤ b by omega)
        have h2 := Nat.sub_add_cancel (show 1 ≤ r by omega)
        have h3 := Nat.sub_add_cancel (show b ≤ r by omega)
        nlinarith [congrArg (fun s => s * r) h1, congrArg (fun s => b * s) h2]
      rw [hm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [rumorSeq, Nat.add_comm a, ← he]
    intro hx
    have hsm : rumorSeq b a y k < r - 1 := by
      have := small (b := b) hy k
      unfold r
      omega
    have hh := step_inj (hc r (by unfold r; omega) (by unfold r; omega))
      (show rumorSeq b a y k < r by omega) (by omega) hx
    omega

private theorem missing_two {b a k y : ℕ} (ha : b ≤ a) (hb : 3 ≤ b) (hk : 2 ≤ k)
    (hc : ∀ r, a < r → r ≤ a + k → Nat.Coprime b r) (hy : y < a) (hs : a + k + 1 = b * b) :
    rumorSeq b a y k ≠ a + k - 1 - b := by
  cases k with
  | zero => omega
  | succ k =>
    let r := k + 1 + a
    let u := a + k - b
    have hu : u + b + 1 = r := by unfold u r; omega
    have hr : r + 1 = b * b := by unfold r; omega
    have hu' : u < r := by omega
    have he : b * u % r = u := by
      have hm : b * u = u + (b - 2) * r := by
        have h2 := Nat.sub_add_cancel (show 2 ≤ b by omega)
        nlinarith [congrArg (fun s => s * r) h2, congrArg (fun s => b * s) hu]
      rw [hm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu']
    rw [rumorSeq, show a + (k + 1) - 1 - b = u by unfold u; omega, ← he]
    intro hx
    have hsm : rumorSeq b a y k < r := by
      have := small (b := b) hy k
      unfold r
      omega
    exact missing ha (by omega) (by omega) (fun r hr hr' => hc r hr (by omega)) hy
      (step_inj (hc r (by unfold r; omega) (by unfold r; omega)) hsm hu' hx)

private theorem fiber_cover {a k w h x : ℕ} {S : Finset ℕ}
    (hw : w > 0) (hm : w * h = a + k + 1) (hh : k + 1 ≤ h)
    (hs : S.card = a) (hr : ∀ s ∈ S, s < a + k) (hn : ∀ s ∈ S, ¬ s ≡ x [MOD w]) :
    h = k + 1 ∧ ∀ s < a + k + 1, s ∉ S → s ≡ x [MOD w] := by
  let f := fun i => x % w + w * i
  let F := (range h).image f
  have hF : F.card = h := by
    have hf : Function.Injective f := by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel hij)
    exact (card_image_of_injOn hf.injOn).trans (card_range h)
  have hcong : ∀ s ∈ F, s ≡ x [MOD w] := by
    intro s hmem
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    show f i % w = x % w
    simp only [f, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hdis : Disjoint S F :=
    disjoint_left.mpr (fun _ hs' hf => hn _ hs' (hcong _ hf))
  have hsub : S ∪ F ⊆ range (a + k + 1) := by
    intro s hmem
    apply mem_range.mpr
    rcases mem_union.mp hmem with h1 | h2
    · have := hr _ h1
      omega
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h2
    have hwi := Nat.mul_le_mul_left w (show i + 1 ≤ h from mem_range.mp hi)
    rw [Nat.mul_succ] at hwi
    have hrw := Nat.mod_lt x hw
    unfold f
    omega
  have hc : (S ∪ F).card = a + h := by rw [card_union_of_disjoint hdis, hs, hF]
  have hle := card_le_card hsub
  rw [card_range, hc] at hle
  have heq := eq_of_subset_of_card_le hsub (by rw [hc, card_range]; omega)
  refine ⟨by omega, fun s hlt hout => hcong s ?_⟩
  have hm' : s ∈ S ∪ F := heq.symm ▸ mem_range.mpr hlt
  exact (mem_union.mp hm').resolve_left hout

/- The equality case in the count would force the next row to be b².
Here a+k and a+k-b are both absent, whence w divides b. -/
private theorem saturated {b a k w h : ℕ} (hb : 3 ≤ b) (ha : b ≤ a) (hc : ∀ r, a < r → r ≤ a + k → Nat.Coprime b r)
    (he : h = k + 1) (hm : w * h = a + k + 1) (hg : h = Nat.gcd b (a + k + 1))
    (hd : w ∣ b) : h = b := by
  have hhb : h ∣ b := hg.symm ▸ Nat.gcd_dvd_left _ _
  have hle := Nat.le_of_dvd (by omega) hhb
  have hw : 1 < w := by
    by_contra hn
    have := Nat.mul_le_mul_right h (show w ≤ 1 by omega)
    simp only [one_mul] at this
    omega
  have hw' : w ∣ h := by
    rw [hg]
    exact Nat.dvd_gcd hd ⟨h, hm.symm⟩
  have hwh := Nat.le_of_dvd (by omega) hw'
  have dh := gap hc hw hd
  obtain ⟨c, hbc⟩ := hhb
  have hcw : c < w := by
    exact Nat.lt_of_mul_lt_mul_right (show c * h < w * h by rw [Nat.mul_comm c]; omega)
  have hco : c ≤ 1 := by
    by_contra hn
    have hcg := gap hc (d := c) (Nat.lt_of_not_ge hn) (by rw [hbc]; exact dvd_mul_left _ _)
    omega
  rcases show c = 0 ∨ c = 1 by omega with heq | heq
  · simp [heq] at hbc
    omega
  · simpa [heq] using hbc.symm

private theorem cover {b a k h w : ℕ} (hb : 3 ≤ b) (ha : b ≤ a) (hk : 0 < k)
    (hc : ∀ r, a < r → r ≤ a + k → Nat.Coprime b r) (hg : h = Nat.gcd b (a + k + 1)) (hh : 1 < h)
    (hw : w * h = a + k + 1) (x : ℕ) :
    ∃ y < a, rumorSeq b a y k ≡ x [MOD w] := by
  classical
  by_contra! hn
  let S := (range a).image (fun y => rumorSeq b a y k)
  have hs : S.card = a := by
    unfold S
    rw [card_image_of_injOn, card_range]
    exact fun _ hy _ hz ht => through hc (mem_range.mp hy) (mem_range.mp hz) ht
  have hr : ∀ s ∈ S, s < a + k := by
    intro s hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    exact small (mem_range.mp hy) _
  have hno : ∀ s ∈ S, ¬ s ≡ x [MOD w] := by
    intro s hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    exact hn y (mem_range.mp hy)
  have hhb : h ∣ b := hg.symm ▸ Nat.gcd_dvd_left _ _
  have hwpos : w > 0 := by
    by_contra! hp
    rw [show w = 0 by omega, zero_mul] at hw
    omega
  obtain ⟨he, hmiss⟩ := fiber_cover hwpos hw (gap hc hh hhb) hs hr hno
  have hp := hmiss (a + k) (by omega) (fun ht => lt_irrefl _ (hr _ ht))
  have hq := hmiss (a + k - b) (by omega) (by
    intro hm
    obtain ⟨y, hy, hy'⟩ := mem_image.mp hm
    exact missing ha (by omega) hk hc (mem_range.mp hy) hy')
  have hd : w ∣ b := by
    have hh' := (Nat.modEq_iff_dvd' (by omega : a + k - b ≤ a + k)).mp (hq.trans hp.symm)
    rwa [show a + k - (a + k - b) = b by omega] at hh'
  have hbe := saturated hb ha hc he hw hg hd
  have hwb : w = b := by
    have h1 := gap hc (d := w) (by
      by_contra! hh'
      have := Nat.mul_le_mul_right h hh'
      simp only [one_mul] at this
      omega) hd
    have h2 := Nat.le_of_dvd (by omega) hd
    omega
  have hu := hmiss (a + k - 1 - b) (by omega) (by
    intro hm
    obtain ⟨y, hy, hy'⟩ := mem_image.mp hm
    exact missing_two ha hb (by omega) hc (mem_range.mp hy)
      (by rw [← hw, hwb, hbe]) hy')
  have hh' := (Nat.modEq_iff_dvd' (by omega : a + k - 1 - b ≤ a + k - b)).mp
    (hu.trans hq.symm)
  rw [show a + k - b - (a + k - 1 - b) = 1 by omega] at hh'
  have := Nat.le_of_dvd (by omega) hh'
  omega

private theorem lift_mod {b m h w x y : ℕ} (hm : w * h = m) (hd : h ∣ b)
    (he : x ≡ y [MOD w]) : (b * x) % m = (b * y) % m := by
  obtain ⟨c, rfl⟩ := hd
  have h1 := (he.mul_left' h).mul_left c
  rw [Nat.mul_comm h w, hm, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm c h] at h1
  exact h1

/-- Every start on a coprime row joins an earlier start within the gap
to the next row sharing a factor with the base. This gap is strictly smaller
than every nontrivial divisor of the base. -/
theorem coprime_merge {b a : ℕ} (hb : 3 ≤ b) (ha : b ≤ a) (hc : Nat.Coprime b (a + 1)) :
    ∃ k : ℕ, 0 < k ∧ (∀ d : ℕ, 1 < d → d ∣ b → k < d) ∧
      (∀ j < k, Nat.Coprime b (a + j + 1)) ∧ ¬ Nat.Coprime b (a + k + 1) ∧
      ∀ z : ℕ, ∃ y < a, rumorSeq b a y (k + 1) = rumorSeq b (a + 1) z k := by
  classical
  have hex : ∃ k, ¬ Nat.Coprime b (a + k + 1) := by
    refine ⟨(b - 1) * (a + 1), fun hc' => ?_⟩
    have hd : b ∣ a + (b - 1) * (a + 1) + 1 := by
      use a + 1
      rw [Nat.sub_mul, one_mul]
      have h := Nat.mul_le_mul_right (a + 1) (show 1 ≤ b by omega)
      rw [one_mul] at h
      omega
    have := Nat.eq_one_of_dvd_coprimes hc' (dvd_refl b) hd
    omega
  let k := Nat.find hex
  have hlast : ¬ Nat.Coprime b (a + k + 1) := Nat.find_spec hex
  have hpos : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, Nat.add_zero] at hlast
    exact hlast hc
  have hbefore : ∀ j < k, Nat.Coprime b (a + j + 1) :=
    fun _ hj => not_not.mp (Nat.find_min hex hj)
  have hc' : ∀ r, a < r → r ≤ a + k → Nat.Coprime b r := by
    intro r hr hr'
    have ht := hbefore (r - a - 1) (by omega)
    rwa [show a + (r - a - 1) + 1 = r by omega] at ht
  let m := a + k + 1
  let h := Nat.gcd b m
  let w := m / h
  have hh : 1 < h := by
    have h1 : h ≠ 1 := hlast
    have h2 : 0 < h := Nat.gcd_pos_of_pos_left m (by omega)
    omega
  have hw : w * h = a + k + 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨k, hpos, fun _ hd hd' => gap hc' hd hd', hbefore, hlast, fun z => ?_⟩
  obtain ⟨y, hy, hy'⟩ := cover hb ha hpos hc' rfl hh hw (rumorSeq b (a + 1) z (k - 1))
  refine ⟨y, hy, ?_⟩
  have hz : rumorSeq b (a + 1) z k =
      b * rumorSeq b (a + 1) z (k - 1) % (a + k + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, rumorSeq]
    rw [show k - 1 + 1 + (a + 1) = a + k + 1 by omega]
  rw [hz, rumorSeq, show k + 1 + a = a + k + 1 by omega]
  exact lift_mod hw (Nat.gcd_dvd_left _ _) hy'


private theorem inverse {u v : ℕ} (hc : Nat.Coprime u v) (hv : 0 < v) {t : ℕ} (ht : t < v) :
    ∃ y < v, (u * y) % v = t := by
  let f := fun y => u * y % v
  have hr : (range v).image f = range v := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨y, _, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ hv)
    · rw [card_image_of_injOn]
      exact fun _ ha _ hb he => step_inj hc (mem_range.mp ha) (mem_range.mp hb) he
  have hm : t ∈ (range v).image f := by rw [hr]; exact mem_range.mpr ht
  obtain ⟨y, hy, h⟩ := mem_image.mp hm
  exact ⟨y, mem_range.mp hy, h⟩

/-- On a non-coprime row the missing final input does not change the image. -/
theorem predecessor {b n x : ℕ} (hg : 1 < Nat.gcd b n) (hx : x < n) :
    (∃ y < n - 1, (b * y) % n = x) ↔ Nat.gcd b n ∣ x := by
  constructor
  · rintro ⟨y, _, rfl⟩
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right b n)).mpr
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b n) y)
  intro hd
  let g := Nat.gcd b n
  have hpos : 0 < g := by unfold g; omega
  have hn : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right b n)
  have hb : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b n)
  have hz : g * (x / g) = x := Nat.mul_div_cancel' hd
  have hlt : x / g < n / g := Nat.lt_of_mul_lt_mul_left
    (show g * (x / g) < g * (n / g) by omega)
  have hcop : Nat.Coprime (b / g) (n / g) := Nat.coprime_div_gcd_div_gcd hpos
  obtain ⟨y, hy, he⟩ := inverse hcop (lt_of_le_of_lt (Nat.zero_le _) hlt) hlt
  have hle := Nat.mul_le_mul_right (n / g) (show 2 ≤ g from hg)
  rw [two_mul, hn] at hle
  refine ⟨y, by omega, ?_⟩
  have hh := congrArg (fun s => g * s) he
  change g * ((b / g) * y % (n / g)) = g * (x / g) at hh
  rw [← Nat.mul_mod_mul_left, ← Nat.mul_assoc, hb, hn, hz] at hh
  exact hh

private theorem index_mod {g h w n z : ℕ} (hg : 1 < g) (hd : g ∣ n) (hm : w * h = n + 1) :
    let j := (g - (h * z) % g) % g
    g ∣ z + w * j := by
  let j := (g - (h * z) % g) % g
  have hlt := Nat.mod_lt (h * z) (show 0 < g by omega)
  have hj : g ∣ h * z + j := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod, show j % g = (g - (h * z) % g) % g by exact Nat.mod_mod _ _,
      Nat.add_mod_mod, Nat.add_sub_of_le hlt.le, Nat.mod_self]
  have he : w * (h * z + j) = n * z + (z + w * j) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, hm, Nat.add_mul, one_mul, Nat.add_assoc]
  have hh : g ∣ w * (h * z + j) := dvd_mul_of_dvd_right hj _
  rw [he] at hh
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd z)).mp hh

/-- A necessary inequality when even a one-step merge is impossible. -/
theorem one_step {b n z g h w : ℕ}
    (hg : 1 < g) (hd : g ∣ n) (hh : h ∣ b) (hm : w * h = n + 1)
    (hz : z < w) (hzn : z < n) (hn : ∀ u < n, g ∣ u → (b * u) % (n + 1) ≠ (b * z) % (n + 1)) :
    h < g ∧ 0 < (h * z) % g ∧ (h * z) % g + h ≤ g + (if z + 1 = w then 1 else 0) := by
  let j := (g - (h * z) % g) % g
  have hle : n ≤ z + w * j := by
    by_contra! hn'
    apply hn _ hn' (index_mod (z := z) hg hd hm)
    apply lift_mod hm hh
    exact Nat.add_mul_mod_self_left _ _ _
  have hwp : 0 < w := by omega
  have hj := Nat.mod_lt (g - (h * z) % g) (show 0 < g by omega)
  change j < g at hj
  have hc : h + (if z + 1 = w then 0 else 1) ≤ j + 1 := by
    split
    · by_contra! hp
      have := Nat.mul_le_mul_left w (show j + 2 ≤ h by omega)
      rw [Nat.mul_add, mul_two, hm] at this
      omega
    · by_contra! hp
      have := Nat.mul_le_mul_left w (show j + 1 ≤ h by omega)
      rw [Nat.mul_succ, hm] at this
      omega
  have hlt : h < g := by
    have hne : h ≠ g := by
      intro he
      have he' : g ∣ n + 1 := by rw [← hm, he]; exact dvd_mul_left _ _
      have h1 := (Nat.dvd_add_right hd).mp he'
      have := Nat.le_of_dvd (by omega) h1
      omega
    split at hc <;> omega
  have hzpos : 0 < (h * z) % g := by
    by_contra! hzero
    have hj0 : j = 0 := by simp [j, show (h * z) % g = 0 by omega]
    rw [hj0, Nat.mul_zero, Nat.add_zero] at hle
    omega
  have hu := Nat.mod_lt (h * z) (show 0 < g by omega)
  have hj' : j = g - (h * z) % g := Nat.mod_eq_of_lt (by omega)
  refine ⟨hlt, hzpos, ?_⟩
  split at hc
  · rw [if_pos (by assumption)]
    omega
  · rw [if_neg (by assumption)]
    omega

private theorem tails {b n z r y j k : ℕ} (hs : n + j = r + k)
    (hm : rumorSeq b n z j = rumorSeq b r y k) (hy : ∃ t, rumorSeq b r y t = 0) :
    ∃ t, rumorSeq b n z t = 0 := by
  obtain ⟨t, ht⟩ := hy
  have hz : rumorSeq b (r + t) 0 k = 0 := by
    clear hs hm
    induction k with
    | zero => rfl
    | succ i ih =>
      simp only [rumorSeq, ih, Nat.mul_zero, Nat.zero_mod]
  use j + t
  rw [← OMA.R_oeis_a177356_R2.restart, hs, hm, OMA.R_oeis_a177356_R2.restart,
    Nat.add_comm k, ← OMA.R_oeis_a177356_R2.restart, ht, hz]

private theorem after_one {b n z y t : ℕ} (ht : 0 < t)
    (he : (b * y) % (n + 1) = (b * z) % (n + 1)) :
    rumorSeq b n y t = rumorSeq b n z t := by
  have h1 : rumorSeq b n y 1 = rumorSeq b n z 1 := by
    simpa only [rumorSeq, Nat.add_comm 1] using he
  rw [show t = 1 + (t - 1) by omega, ← OMA.R_oeis_a177356_R2.restart, h1,
    OMA.R_oeis_a177356_R2.restart]

/-- At a multiple of the base we need only the smallest representative
of each new value at the next multiple. -/
def H1 : Prop :=
  ∀ b n z : ℕ, 3 ≤ b → b ≤ n → b ∣ n → 0 < z → z < n → ¬ b ∣ z →
    (∀ y < n, (b ∣ y ∨ y < z) → rumorSeq b n y b ≠ rumorSeq b n z b) →
    ∃ t, rumorSeq b n z t = 0

/-- For partial common factors, keep only a descending pair of gcds.
The modular inequality tests for one-step merges without searching for a predecessor. -/
def H2 : Prop :=
  ∀ b n z : ℕ, 3 ≤ b → b ≤ n →
    let g := Nat.gcd b n
    let h := Nat.gcd b (n + 1)
    let w := (n + 1) / h
    let r := (h * z) % g
    let k := b - n % b
    1 < g → g < b → h < g → 0 < z → z < n → z < w → 0 < r →
    r + h ≤ g + (if z + 1 = w then 1 else 0) →
    (∀ y < n, (g ∣ y ∨ y < z) → rumorSeq b n y k ≠ rumorSeq b n z k) →
    ∃ t, rumorSeq b n z t = 0

theorem descend (h1 : H1) (h2 : H2) {b n z : ℕ} (hb : 3 ≤ b) (hn : b ≤ n)
    (hz : z < n) (hg : 1 < Nat.gcd b n)
    (ih : ∀ y < n - 1, ∃ t, rumorSeq b (n - 1) y t = 0)
    (iz : ∀ y < z, ∃ t, rumorSeq b n y t = 0) : ∃ t, rumorSeq b n z t = 0 := by
  let g := Nat.gcd b n
  let h := Nat.gcd b (n + 1)
  let w := (n + 1) / h
  let k := b - n % b
  have hk : 0 < k := Nat.sub_pos_of_lt (Nat.mod_lt n (by omega))
  have hw : w * h = n + 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  by_cases hex : ∃ y < n, (g ∣ y ∨ y < z) ∧ rumorSeq b n y k = rumorSeq b n z k
  · obtain ⟨y, hy, hwhy, hmer⟩ := hex
    apply tails rfl hmer.symm
    rcases hwhy with hdy | hlt
    · obtain ⟨x, hx, hx'⟩ := (predecessor hg hy).mpr hdy
      apply tails (j := 0) (k := 1) (by omega) _ (ih x hx)
      change y = b * x % (1 + (n - 1))
      rw [show 1 + (n - 1) = n by omega, hx']
    exact iz _ hlt
  have hn' : ∀ y < n, (g ∣ y ∨ y < z) → rumorSeq b n y k ≠ rumorSeq b n z k :=
    fun y hy hr hm => hex ⟨y, hy, hr, hm⟩
  have hnd : ¬ g ∣ z := fun hd => hn' z hz (.inl hd) rfl
  have hzp : 0 < z := Nat.pos_of_ne_zero (fun he => hnd (he.symm ▸ dvd_zero _))
  have hgb : g ≤ b := Nat.gcd_le_left _ (by omega)
  by_cases hgb' : g = b
  · have hd : b ∣ n := hgb' ▸ (show g ∣ n from Nat.gcd_dvd_right _ _)
    have he : k = b := by simp [k, Nat.mod_eq_zero_of_dvd hd]
    rw [hgb', he] at hn'
    exact h1 _ _ _ hb hn hd hzp hz (by rwa [← hgb']) hn'
  have hzw : z < w := by
    apply Nat.lt_of_not_ge
    intro hle
    have hwp : 0 < w := Nat.pos_of_dvd_of_pos (show w ∣ n + 1 from ⟨h, hw.symm⟩) (by omega)
    have hy : z % w < z := lt_of_lt_of_le (Nat.mod_lt z hwp) hle
    apply hn' (z % w) (by omega) (.inr hy)
    exact after_one hk (lift_mod hw (Nat.gcd_dvd_left _ _) (Nat.mod_modEq z w))
  obtain ⟨hgh, hpos, hineq⟩ :=
    one_step (show 1 < g from hg) (Nat.gcd_dvd_right b n) (Nat.gcd_dvd_left b (n + 1))
      hw hzw hz (fun u hu hd he => hn' u hu (.inl hd) (after_one hk he))
  exact h2 b n z hb hn hg (show g < b by omega) hgh hzp hz hzw hpos hineq hn'

/-- A row can retain at most floor(n / b) starts under the last
test in H1 and H2, independently of the gcd and of any search cutoff. -/
theorem survivor_bound {b n : ℕ} (hb : 3 ≤ b) (hn : b ≤ n) (S : Finset ℕ)
    (hr : ∀ z ∈ S, z < n)
    (hnew : ∀ z ∈ S, ∀ y < n, (Nat.gcd b n ∣ y ∨ y < z) →
      rumorSeq b n y (b - n % b) ≠ rumorSeq b n z (b - n % b)) :
    S.card ≤ n / b := by
  let t := b - n % b
  let f := fun z => rumorSeq b n z t
  have hp : 0 < t := Nat.sub_pos_of_lt (Nat.mod_lt n (by omega))
  have hm : n + t = b * (n / b + 1) := by
    have := Nat.mod_add_div n b
    rw [Nat.mul_succ]
    unfold t at *
    omega
  have hf : ∀ z, b ∣ f z := by
    intro z
    unfold f
    rw [← Nat.sub_add_cancel hp, rumorSeq, Nat.sub_add_cancel hp, Nat.add_comm t, hm]
    exact (Nat.dvd_mod_iff (dvd_mul_right b _)).mpr (dvd_mul_right _ _)
  have hzero : ∀ j, rumorSeq b n 0 j = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [rumorSeq, ih, Nat.mul_zero, Nat.zero_mod]
  have hpos : ∀ z ∈ S, 0 < f z / b := by
    intro z hz
    by_contra! h
    have h0 := Nat.mul_div_cancel' (hf z)
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at h0
    exact hnew z hz 0 (by omega) (.inl (dvd_zero _)) ((hzero t).trans h0)
  have hinj : Set.InjOn (fun z => f z / b - 1) ↑S := by
    intro x hx y hy he
    have h1 := hpos x hx
    have h2 := hpos y hy
    change f x / b - 1 = f y / b - 1 at he
    have hxy : f x = f y := by
      calc
        _ = b * (f x / b) := (Nat.mul_div_cancel' (hf x)).symm
        _ = b * (f y / b) := by rw [show f x / b = f y / b by omega]
        _ = _ := Nat.mul_div_cancel' (hf y)
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim (hnew y hy x (hr x hx) (.inr h) hxy)
    · exact h
    · exact False.elim (hnew x hx y (hr y hy) (.inr h) hxy.symm)
  have hsub : S.image (fun z => f z / b - 1) ⊆ range (n / b) := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    have hl : f z < n + t := small (hr z hz) _
    rw [hm] at hl
    have hu := Nat.lt_of_mul_lt_mul_left (show b * (f z / b) < b * (n / b + 1) by
      rw [Nat.mul_div_cancel' (hf z)]
      exact hl)
    have := hpos z hz
    exact mem_range.mpr (by omega)
  have hcc := card_le_card hsub
  rwa [card_image_of_injOn hinj, card_range] at hcc

private theorem normalized (h1 : H1) (h2 : H2) {b : ℕ} (hb : 3 ≤ b)
    (n z : ℕ) (hz : z < n) : ∃ m, rumorSeq b n z m = 0 := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases hn : n < b
    · have hp : 0 < b - n := by omega
      use b - n - 1 + 1
      rw [rumorSeq, show b - n - 1 + 1 + n = b by omega, Nat.mul_mod_right]
    have he : n - 1 + 1 = n := by omega
    have hd : ∀ y < n - 1, ∃ m, rumorSeq b (n - 1) y m = 0 :=
      ih (n - 1) (by omega)
    by_cases hc : Nat.Coprime b n
    · have hne : b ≠ n := fun h =>
        have hd' := Nat.eq_one_of_dvd_coprimes hc (dvd_refl b) (by rw [h])
        by omega
      obtain ⟨k, _, _, _, _, hall⟩ :=
        coprime_merge hb (show b ≤ n - 1 by omega) (by rwa [he])
      obtain ⟨y, hy, hmer⟩ := hall z
      rw [he] at hmer
      exact tails (by omega) hmer.symm (hd y hy)
    have hg : 1 < Nat.gcd b n := by
      have hpos := Nat.gcd_pos_of_pos_left n (show 0 < b by omega)
      have hne : Nat.gcd b n ≠ 1 := hc
      omega
    induction z using Nat.strong_induction_on with
    | h z iz =>
      exact descend h1 h2 hb (by omega) hz hg hd (fun y hy => iz y hy (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a177356_R2.H2 := by
  intro h1 h2 b n z hb _ _ _ hz _
  exact normalized h1 h2 hb n z hz

end OMA.R_oeis_a177356_R2_H2_R1
