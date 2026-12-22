import OMAReductions.R_oeis_a323742_R1

/-!
An effective descent for simultaneous palindromes in three consecutive bases.
For any fixed length L a least counterexample is bounded in terms of L only.
The set of admissible bases is effectively eventually periodic.
The reduction uses congruences at L+1 fixed integer points, digit rounding,
pigeonhole and polynomial interpolation. No finite search is assumed here.

The prefix and interior conditions are those of PanoramicaSystems
(PR #265721). For qualitative eventual periodicity, compare Bogart,
Goodrick and Woods, Parametric Presburger Arithmetic, Theorem 1.15
(arXiv:1608.08520). Here a direct digit argument gives explicit bounds
and an arithmetic progression through a witness and an earlier base.
-/
namespace OMA.R_oeis_a323742_R1_H4_R1

open OMA.S_oeis_a323742
open Polynomial

/- Two proportional roundings leave every old digit in the smaller base,
and never erase a nonzero leading digit. -/
private lemma digit_cut {d v s t : ℕ} (hd : d ≤ v) (hs : s < t) (ht : t < v) :
    let a := s*d/v
    let c := t*d/v
    a ≤ c ∧ c ≤ d ∧ d-c+a+(t-s) ≤ v ∧ (0 < d → 0 < d-c+a) ∧ c-a ≤ t-s := by
  let a := s*d/v
  let c := t*d/v
  have hv : 0 < v := by omega
  have hac : a ≤ c := Nat.div_le_div_right (Nat.mul_le_mul_right d hs.le)
  have hcd : c ≤ d := Nat.div_le_of_le_mul (Nat.mul_le_mul_right d ht.le)
  have hcd' : 0 < d → c < d := by
    intro hp
    exact (Nat.div_lt_iff_lt_mul hv).mpr (by rw [Nat.mul_comm d]; exact Nat.mul_lt_mul_of_pos_right ht hp)
  have h1 : v*a ≤ s*d := Nat.mul_div_le _ _
  have h2 : t*d < v*(c+1) := by
    have h := Nat.div_add_mod (t*d) v
    have h' := Nat.mod_lt (t*d) hv
    rw [Nat.mul_succ]
    unfold c
    omega
  have h3 : d+a+t ≤ v+c+s := by
    have he := Nat.mul_le_mul_right (v-d) (show t ≤ v+s by omega)
    have he' : t*v-t*d ≤ (v+s)*v-(v+s)*d := by simpa only [Nat.mul_sub] using he
    have h4 : t*v+(v+s)*d ≤ (v+s)*v+t*d := by
      have hvd := Nat.mul_le_mul_left (v+s) hd
      omega
    have h5 : v*(d+a+t) < v*((v+c+s)+1) := by nlinarith
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h5)
  have h4 : c+s ≤ a+t := by
    have hh : v*c ≤ t*d := Nat.mul_div_le _ _
    have ha : s*d < v*(a+1) := by
      have h := Nat.div_add_mod (s*d) v
      have h' := Nat.mod_lt (s*d) hv
      rw [Nat.mul_succ]
      unfold a
      omega
    have hm := Nat.mul_le_mul_left (t-s) hd
    rw [Nat.sub_mul, Nat.sub_mul] at hm
    have hu : t*d+s*v ≤ t*v+s*d := by
      have h := Nat.mul_le_mul_right v hs.le
      omega
    have hv' : v*(c+s) < v*((a+t)+1) := by nlinarith
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hv')
  change a ≤ c ∧ c ≤ d ∧ d-c+a+(t-s) ≤ v ∧ (0 < d → 0 < d-c+a) ∧ c-a ≤ t-s
  exact ⟨hac, hcd, by omega, fun hp => Nat.add_pos_left (Nat.sub_pos_of_lt (hcd' hp)) _, by omega⟩

private lemma reduced_digits {b n s t L : ℕ} (hb : 2 ≤ b) (hs : s < t) (ht : t < b-1)
    (hp : IsPalindromeWithDigits b L n) (r : ℕ) :
    let ds := (b.digits n).map fun d => d - t*d/(b-1) + s*d/(b-1) + r*(t*d/(b-1)-s*d/(b-1))
    IsPalindromeWithDigits (b-(t-s)+r*(t-s)) L (Nat.ofDigits (b-(t-s)+r*(t-s)) ds) := by
  intro ds
  have he : (b-(t-s)+r*(t-s)).digits (Nat.ofDigits (b-(t-s)+r*(t-s)) ds) = ds := by
    apply Nat.digits_ofDigits _ (by omega)
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have hu := Nat.digits_lt_base hb hd
      have h := digit_cut (d := d) (by omega) hs ht
      have h' := Nat.mul_le_mul_left r h.2.2.2.2
      omega
    · intro hn
      have hne : n ≠ 0 := by
        intro h
        simp [ds, h] at hn
      have hh := Nat.getLast_digit_ne_zero b hne
      have hlt := Nat.digits_lt_base hb (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hne :
        b.digits n ≠ []))
      unfold ds
      rw [List.getLast_map]
      have hd := (digit_cut (d := (b.digits n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hne))
        (by omega) hs ht).2.2.2.1 (Nat.pos_of_ne_zero hh)
      exact Nat.ne_of_gt (Nat.add_pos_left hd _)
  unfold IsPalindromeWithDigits
  rw [he]
  exact ⟨by simpa only [ds, List.length_map] using hp.1,
    by simp only [ds, ← List.map_reverse, hp.2]⟩

private lemma cut_value {v s t : ℕ} (hs : s < t) (ht : t < v)
    (ds : List ℕ) (hd : ∀ d ∈ ds, d ≤ v) (x : ℤ) (r : ℕ) :
    Nat.ofDigits x (ds.map fun d => d - t*d/v + s*d/v + r*(t*d/v-s*d/v)) =
    Nat.ofDigits x ds + ((r : ℤ)-1) * (Nat.ofDigits x (ds.map fun d => t*d/v) -
      Nat.ofDigits x (ds.map fun d => s*d/v)) := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih =>
    have hh := digit_cut (hd d (by simp)) hs ht
    simp only [List.map_cons, Nat.ofDigits, Nat.cast_add, Nat.cast_sub hh.2.1, Nat.cast_mul,
      Nat.cast_sub hh.1]
    rw [ih (fun d' h => hd d' (by simp [h]))]
    ring

private lemma eval_digits (ds : List ℕ) (h x : ℕ) :
    eval (x : ℤ) (Nat.ofDigits (X + (h : ℤ[X])) ds) = (Nat.ofDigits (x+h) ds : ℕ) := by
  rw [Nat.coe_ofDigits]
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih =>
    simp only [Nat.ofDigits, eval_add, eval_mul, eval_natCast, eval_X, ih, Nat.cast_add]

private lemma degree_digits (ds : List ℕ) (h : ℕ) :
    (Nat.ofDigits (X + (h : ℤ[X])) ds).natDegree ≤ ds.length-1 := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih =>
    have hp : (X + (h : ℤ[X])).natDegree ≤ 1 :=
      le_trans (natDegree_add_le _ _) (by simp)
    by_cases hds : ds = []
    · simp [hds, Nat.ofDigits]
    have hl : 0 < ds.length := List.length_pos_iff.mpr hds
    simp only [Nat.ofDigits, List.length_cons]
    exact le_trans (natDegree_add_le _ _) (max_le (by simp)
      (le_trans natDegree_mul_le (by omega)))

private lemma congr_digits {b x : ℕ} (hx : x ≤ b) (ds : List ℕ) (h : ℕ) :
    Nat.ofDigits (b+h) ds ≡ Nat.ofDigits (x+h) ds [MOD b-x] := by
  have hm : b ≡ x [MOD b-x] := ((Nat.modEq_iff_dvd' hx).mpr (dvd_refl _)).symm
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simpa only [Nat.ofDigits, Nat.cast_id] using ((hm.add_right h).mul ih).add_left d

private lemma digit_error {m v t d L : ℕ} (hv : 0 < v) (hvm : v ≤ 2*m)
    (h1 : m ≤ v + (L+2)) (h2 : v ≤ m + (L+2)) (hd : d ≤ v) (ht : t ≤ v) :
    |(m : ℤ) * ↑(t*d/v) - (t : ℤ) * d| ≤ ↑(2*(L+3)*m) := by
  let a := t*d/v
  have hav : a ≤ v := le_trans (Nat.div_le_of_le_mul (Nat.mul_le_mul_right d ht)) hd
  have ha : v*a ≤ t*d := Nat.mul_div_le _ _
  have hb : t*d ≤ v*a + v := by
    have huh := Nat.mod_lt (t*d) hv
    have ht' := Nat.div_add_mod (t*d) v
    unfold a
    omega
  have h3 := Nat.mul_le_mul_right a h1
  have h4 := Nat.mul_le_mul_right a h2
  rw [Nat.add_mul] at h3 h4
  have h5 := Nat.mul_le_mul_left (L+2) hav
  have h6 : (L+2)*v+v ≤ 2*(L+3)*m := by
    have := Nat.mul_le_mul_left (L+3) hvm
    nlinarith
  have hx : m*a ≤ t*d + 2*(L+3)*m := by omega
  have hy : t*d ≤ m*a + 2*(L+3)*m := by omega
  change |(m : ℤ)*a-(t : ℤ)*d| ≤ ↑(2*(L+3)*m)
  rw [abs_le]
  constructor
  · have hu : (t : ℤ)*d ≤ (m : ℤ)*a + ↑(2*(L+3)*m) := by exact_mod_cast hy
    linarith
  · have hu : (m : ℤ)*a ≤ (t : ℤ)*d + ↑(2*(L+3)*m) := by exact_mod_cast hx
    linarith

private lemma list_error {b h x t L : ℕ} (hb : 2*(L+3) ≤ b) (hh : h ≤ 2) (hx : x ≤ L)
    (ht : t < b-1) (ds : List ℕ) (hd : ∀ d ∈ ds, d < b+h) :
    |(↑(b-x) : ℤ) * ↑(Nat.ofDigits (x+h) (ds.map fun d => t*d/(b+h-1))) -
        (t : ℤ) * ↑(Nat.ofDigits (x+h) ds)| ≤
        ↑(2*(L+3)*(b-x)*(L+3)^ds.length) := by
  induction ds with
  | nil => simp [Nat.ofDigits]; positivity
  | cons d ds ih =>
    have hdi := hd d (by simp)
    have hde := digit_error (m := b-x) (v := b+h-1) (d := d) (t := t) (L := L)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hrec := ih (fun u hu => hd u (by simp [hu]))
    let a : ℤ := ↑(b-x)*↑(t*d/(b+h-1)) - (t : ℤ)*d
    let e : ℤ := ↑(b-x)*↑(Nat.ofDigits (x+h) (ds.map fun u => t*u/(b+h-1))) -
      (t : ℤ)*↑(Nat.ofDigits (x+h) ds)
    have hp : 1 ≤ (L+3)^ds.length := Nat.pow_pos (by omega)
    have hfinal : 2*(L+3)*(b-x)+(x+h)*(2*(L+3)*(b-x)*(L+3)^ds.length) ≤
        2*(L+3)*(b-x)*(L+3)^(ds.length+1) := by
      have hp' : 1+(x+h)*(L+3)^ds.length ≤ (L+3)^(ds.length+1) := by
        rw [pow_succ]
        nlinarith [Nat.mul_le_mul_right ((L+3)^ds.length) (by omega : x+h+1 ≤ L+3)]
      convert Nat.mul_le_mul_left (2*(L+3)*(b-x)) hp' using 1
      ring
    simp only [List.map_cons, Nat.ofDigits, List.length_cons, Nat.cast_id]
    rw [show (↑(b-x) : ℤ) * ↑(t*d/(b+h-1) + (x+h) *
         Nat.ofDigits (x+h) (ds.map fun u => t*u/(b+h-1))) -
         (t : ℤ)*↑(d + (x+h)*Nat.ofDigits (x+h) ds) = a + ↑(x+h) * e by
           unfold a e
           push_cast
           ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ↑(x+h))]
    have hle : ↑(2*(L+3)*(b-x)) + (↑(x+h) : ℤ)*↑(2*(L+3)*(b-x)*(L+3)^ds.length)
        ≤ ↑(2*(L+3)*(b-x)*(L+3)^(ds.length+1)) := by exact_mod_cast hfinal
    exact le_trans (add_le_add hde (mul_le_mul_of_nonneg_left hrec (by positivity))) hle

private lemma scaled_error {m t r : ℕ} {f a : ℤ} (hm : 0 < m) (hd : (m : ℤ) ∣ f)
    (he : |(m : ℤ)*a - t*f| ≤ (m : ℤ)*r) :
    |a - (t : ℤ)*(f/m)| ≤ (r : ℤ) := by
  have hm' : 0 < (m : ℤ) := by omega
  apply le_of_mul_le_mul_left _ hm'
  rw [← abs_of_pos hm', ← abs_mul, mul_sub, mul_left_comm (m : ℤ) (t : ℤ),
    abs_of_pos hm', Int.mul_ediv_cancel' hd]
  exact he

private lemma encode {α β : Type} {r : ℕ} (w : α → β → ℤ)
    (hw : ∀ i j, |w i j| ≤ (r : ℤ)) :
    ∃ e : α → β → Fin (2*r+1), ∀ i j, e i = e j → ∀ a, w i a = w j a := by
  let e : α → β → Fin (2*r+1) := fun i j =>
    ⟨(w i j+r).toNat, by have := abs_le.mp (hw i j); omega⟩
  refine ⟨e, fun i j he a => ?_⟩
  have h := congrArg Fin.val (congrFun he a)
  change (w i a+r).toNat = (w j a+r).toNat at h
  have := abs_le.mp (hw i a)
  have := abs_le.mp (hw j a)
  omega

private lemma interpolate {L b y h : ℕ} (hy : y ≠ b) (hL : 0 < L)
    (as bs cs ds : List ℕ)
    (h1 : as.length = L) (h2 : bs.length = L) (h3 : cs.length = L) (h4 : ds.length = L)
    (he : ∀ x : ℕ, x ≤ L →
      ((b : ℤ)-x)*(↑(Nat.ofDigits (x+h) cs) - ↑(Nat.ofDigits (x+0) ds : ℕ)) =
      ((y : ℤ)-x)*(↑(Nat.ofDigits (x+h) as) - ↑(Nat.ofDigits (x+0) bs : ℕ))) :
    Nat.ofDigits (y+h) cs = Nat.ofDigits y ds := by
  let p : ℤ[X] := ((b : ℤ[X])-X)*(Nat.ofDigits (X+(h : ℤ[X])) cs -
    Nat.ofDigits (X+((0 : ℕ) : ℤ[X])) ds)
  let q : ℤ[X] := ((y : ℤ[X])-X)*(Nat.ofDigits (X+(h : ℤ[X])) as -
    Nat.ofDigits (X+((0 : ℕ) : ℤ[X])) bs)
  have hdeg : ∀ (a : ℕ) (us vs : List ℕ), us.length = L → vs.length = L →
      (((a : ℤ[X])-X)*(Nat.ofDigits (X+(h : ℤ[X])) us -
        Nat.ofDigits (X+((0 : ℕ) : ℤ[X])) vs)).natDegree ≤ L := by
    intro a us vs hul hvl
    have hd : ((a : ℤ[X])-X).natDegree ≤ 1 :=
      le_trans (natDegree_sub_le _ _) (by simp)
    have hd' := le_trans (natDegree_sub_le _ _)
      (max_le_max (degree_digits us h) (degree_digits vs 0))
    rw [hul, hvl, max_self] at hd'
    exact le_trans natDegree_mul_le (by omega)
  have heq : p = q := by
    apply eq_of_natDegree_lt_card_of_eval_eq p q (f := fun i : Fin (L+1) => (i.val : ℤ))
    · exact fun i j hh => Fin.ext (by simpa using hh)
    · intro i
      simpa only [p, q, eval_mul, eval_sub, eval_natCast, eval_X, eval_digits] using he i.val (by omega)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (hdeg b cs ds h3 h4) (hdeg y as bs h1 h2))
  have ht := congrArg (eval (y : ℤ)) heq
  simp only [p, q, eval_mul, eval_sub, eval_natCast, eval_X, eval_digits, sub_self, zero_mul] at ht
  have hh := (mul_eq_zero.mp ht).resolve_left (by omega)
  simpa using sub_eq_zero.mp hh

private lemma cut_at {v s t x : ℕ} (hs : s < t) (ht : t < v)
    (ds : List ℕ) (hd : ∀ d ∈ ds, d ≤ v) (r : ℕ) :
    (↑(Nat.ofDigits x (ds.map fun d => d - t*d/v + s*d/v + r*(t*d/v-s*d/v)) : ℕ) : ℤ) =
      ↑(Nat.ofDigits x ds : ℕ) + ((r : ℤ)-1)*(↑(Nat.ofDigits x (ds.map fun d => t*d/v) : ℕ) -
      ↑(Nat.ofDigits x (ds.map fun d => s*d/v) : ℕ)) := by
  simp only [Nat.coe_ofDigits]
  exact cut_value hs ht ds hd _ r

private lemma code_pair {b L h : ℕ} (hL : 0 < L) (hb : 2*(L+3) ≤ b) (hh : h ≤ 2)
    (as bs : List ℕ) (ha : as.length = L) (hc : bs.length = L)
    (hda : ∀ d ∈ as, d < b+h) (hdb : ∀ d ∈ bs, d < b)
    (he : Nat.ofDigits (b+h) as = Nat.ofDigits b bs) :
    let R := 4*(L+3)*(L+3)^L
    ∃ e : Fin (b-1) → Fin (L+1) → Fin (2*R+1),
      ∀ s t : Fin (b-1), s < t → e s = e t →
        ∀ r : ℕ, let y := b-(t.val-s.val)+r*(t.val-s.val)
        y ≠ b →
        Nat.ofDigits (y+h) (as.map fun d => d-t.val*d/(b+h-1)+s.val*d/(b+h-1) +
          r*(t.val*d/(b+h-1)-s.val*d/(b+h-1))) =
        Nat.ofDigits y (bs.map fun d => d-t.val*d/(b-1)+s.val*d/(b-1) +
          r*(t.val*d/(b-1)-s.val*d/(b-1))) := by
  intro R
  let F := fun x : ℕ => (↑(Nat.ofDigits (x+h) as : ℕ) : ℤ) - ↑(Nat.ofDigits (x+0) bs : ℕ)
  let A := fun t x : ℕ =>
    (↑(Nat.ofDigits (x+h) (as.map fun d => t*d/(b+h-1)) : ℕ) : ℤ) -
    ↑(Nat.ofDigits (x+0) (bs.map fun d => t*d/(b-1)) : ℕ)
  have hd : ∀ x ≤ L, (↑(b-x) : ℤ) ∣ F x := by
    intro x hx
    have h₁ := congr_digits (by omega : x ≤ b) as h
    have h₂ := congr_digits (by omega : x ≤ b) bs 0
    rw [Nat.add_zero b, ← he] at h₂
    exact Nat.modEq_iff_dvd.mp (h₂.symm.trans h₁)
  let w : Fin (b-1) → Fin (L+1) → ℤ := fun t x =>
    A t.val x.val - (t.val : ℤ)*(F x.val / ↑(b-x.val))
  have hw : ∀ t x, |w t x| ≤ (R : ℤ) := by
    intro t x
    have hx : x.val ≤ L := by omega
    apply scaled_error (by omega : 0 < b-x.val) (hd x.val hx)
    have h₁ := list_error hb hh hx t.isLt as hda
    have h₂ := list_error hb (by omega : 0 ≤ 2) hx t.isLt bs (by simpa using hdb)
    rw [ha] at h₁
    rw [hc, Nat.add_zero b] at h₂
    have hu : (↑(b-x.val) : ℤ) * R =
        2*↑(2*(L+3)*(b-x.val)*(L+3)^L) := by
      unfold R
      push_cast
      ring
    rw [hu]
    unfold F A
    exact abs_le.mpr (by
      have hu₁ := abs_le.mp h₁
      have hu₂ := abs_le.mp h₂
      constructor <;> linarith)
  obtain ⟨e, he'⟩ := encode w hw
  refine ⟨e, fun s t hst heq => ?_⟩
  intro r y hy
  have hs : s.val < t.val := hst
  have ht : t.val < b-1 := t.isLt
  apply interpolate hy hL as bs _ _ ha hc (by simpa using ha) (by simpa using hc)
  intro x hx
  rw [cut_at (v := b+h-1) hs (by omega) as (fun d hd => by have := hda d hd; omega) r,
    cut_at hs ht bs (fun d hd => by have := hdb d hd; omega) r]
  have huw := he' s t heq ⟨x, by omega⟩
  change A s.val x - (s.val : ℤ)*(F x / ↑(b-x)) =
    A t.val x - (t.val : ℤ)*(F x / ↑(b-x)) at huw
  have hv := congrArg (fun a : ℤ => (↑(b-x) : ℤ)*a) huw
  rw [mul_sub _ (A s.val x), mul_sub _ (A t.val x), mul_left_comm (↑(b-x) : ℤ) (s.val : ℤ),
    mul_left_comm (↑(b-x) : ℤ) (t.val : ℤ), Int.mul_ediv_cancel' (hd x hx)] at hv
  have hxe : (↑(b-x) : ℤ) = (b : ℤ)-x := by omega
  have hye : (y : ℤ) = (b : ℤ) + ((r : ℤ)-1)*((t.val : ℤ)-s.val) := by
    unfold y
    rw [Nat.cast_add, Nat.cast_sub (by omega : t.val-s.val ≤ b), Nat.cast_mul,
      Nat.cast_sub hs.le]
    ring
  rw [hxe] at hv
  rw [hye]
  unfold F A at hv
  linarith only [congrArg (fun z : ℤ => ((r : ℤ)-1)*z) hv]

/-- Compare rounded residuals at times which are multiples of D. -/
private lemma collision {b L R D : ℕ}
    (a c : Fin (b-1) → Fin (L+1) → Fin (2*R+1))
    (hD : 0 < D) (hb : D*((2*R+1)^(L+1))^2 < b-1) :
    ∃ s t : Fin (b-1), s < t ∧ D ∣ t.val-s.val ∧ t.val-s.val ≤ D*((2*R+1)^(L+1))^2 ∧
      a s = a t ∧ c s = c t := by
  let m := ((2*R+1)^(L+1))^2
  let u := fun i : Fin (m+1) => (⟨D*i.val,
    lt_of_le_of_lt (Nat.mul_le_mul_left D (by change i.val ≤ m; omega)) hb⟩ : Fin (b-1))
  let f := fun i : Fin (m+1) => (a (u i), c (u i))
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    unfold m
    rw [pow_two]
    exact Nat.lt_succ_self _)
  have hii : ∀ i j, i < j → f i = f j →
      ∃ s t : Fin (b-1), s < t ∧ D ∣ t.val-s.val ∧ t.val-s.val ≤ D*m ∧
        a s = a t ∧ c s = c t := by
    intro i j hl he'
    refine ⟨u i,u j,Nat.mul_lt_mul_of_pos_left hl hD,?_,?_,
      congrArg Prod.fst he',congrArg Prod.snd he'⟩
    · exact Nat.dvd_sub (dvd_mul_right D j.val) (dvd_mul_right D i.val)
    · change D*j.val-D*i.val ≤ D*m
      exact le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left D (by omega))
  rcases lt_or_gt_of_ne hij with h | h
  · exact hii i j h he
  · exact hii j i h he.symm

/-- Force the step to be a multiple of any given modulus. -/
theorem progression_mod {b L N D : ℕ} (hD : 0 < D) (hL : 0 < L) (hb : 2*(L+3) ≤ b)
    (hcap : D*((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2 < b-1)
    (h : ∀ i < 3, IsPalindromeWithDigits (b+i) L N) :
    ∃ p : ℕ, 0 < p ∧ D ∣ p ∧ p ≤ D*((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2 ∧ 2 ≤ b-p ∧
      ∀ r : ℕ, ∃ M, ∀ i < 3, IsPalindromeWithDigits (b-p+r*p+i) L M := by
  have h0 : IsPalindromeWithDigits b L N := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have hdb : ∀ d ∈ b.digits N, d < b := fun _ hd => Nat.digits_lt_base (by omega) hd
  obtain ⟨u,hu⟩ := code_pair (h := 1) hL hb (by omega) _ _ h1.1 h0.1
    (fun _ hd => Nat.digits_lt_base (by omega) hd) hdb (by rw [Nat.ofDigits_digits, Nat.ofDigits_digits])
  obtain ⟨v,hv⟩ := code_pair (h := 2) hL hb (by omega) _ _ h2.1 h0.1
    (fun _ hd => Nat.digits_lt_base (by omega) hd) hdb (by rw [Nat.ofDigits_digits, Nat.ofDigits_digits])
  obtain ⟨s,t,hs,hd,hle,hu',hv'⟩ := collision u v hD hcap
  have hs' : s.val < t.val := hs
  refine ⟨t.val-s.val, by omega, hd, hle, by omega, ?_⟩
  intro r
  let y := b-(t.val-s.val)+r*(t.val-s.val)
  by_cases hy : y = b
  · exact ⟨N, by change ∀ i < 3, IsPalindromeWithDigits (y+i) L N; rwa [hy]⟩
  let m := Nat.ofDigits y ((b.digits N).map fun d =>
    d-t.val*d/(b-1)+s.val*d/(b-1)+r*(t.val*d/(b-1)-s.val*d/(b-1)))
  have he1 : b+1-(t.val-s.val)+r*(t.val-s.val) = y+1 := by unfold y; omega
  have he2 : b+2-(t.val-s.val)+r*(t.val-s.val) = y+2 := by unfold y; omega
  refine ⟨m, ?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · exact reduced_digits (by omega) hs' t.isLt h0 r
  · have he := reduced_digits (by omega) hs' (by omega : t.val < b+1-1) h1 r
    dsimp only at he
    rw [he1] at he
    have hh := hu s t hs hu' r hy
    change Nat.ofDigits (y+1) _ = m at hh
    rwa [hh] at he
  · have he := reduced_digits (by omega) hs' (by omega : t.val < b+2-1) h2 r
    dsimp only at he
    rw [he2] at he
    have hh := hv s t hs hv' r hy
    change Nat.ofDigits (y+2) _ = m at hh
    rwa [hh] at he

/-- In fact the original base is the second term of a ray with bounded step. -/
theorem progression {b L N : ℕ} (hL : 0 < L) (hb : 2*(L+3) ≤ b)
    (hcap : ((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2 < b-1)
    (h : ∀ i < 3, IsPalindromeWithDigits (b+i) L N) :
    ∃ p : ℕ, 0 < p ∧ p ≤ ((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2 ∧ 2 ≤ b-p ∧
      ∀ r : ℕ, ∃ M, ∀ i < 3, IsPalindromeWithDigits (b-p+r*p+i) L M := by
  obtain ⟨p,hp,_,hle,hs⟩ := progression_mod (D := 1) (by omega) hL hb (by simpa using hcap) h
  exact ⟨p,hp,by simpa using hle,hs⟩

/-- Every triple in a sufficiently large base can be moved to a smaller
triple of the same length. The bound is explicit and depends only on L. -/
theorem descent {b L N : ℕ} (hL : 0 < L) (hb : 2*(L+3) ≤ b)
    (hcap : ((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2 < b-1)
    (h : ∀ i < 3, IsPalindromeWithDigits (b+i) L N) :
    ∃ b' N', 2 ≤ b' ∧ b' < b ∧ b-b' ≤ ((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2 ∧
      ∀ i < 3, IsPalindromeWithDigits (b'+i) L N' := by
  obtain ⟨p,hp,hcap',hbase,hs⟩ := progression hL hb hcap h
  obtain ⟨M,hM⟩ := hs 0
  simp only [zero_mul, Nat.add_zero] at hM
  exact ⟨b-p,M,hbase,by omega,by omega,hM⟩

/-- A nonempty set of admissible bases has a least member in this finite interval. -/
theorem small_witness {L : ℕ} (hL : 0 < L)
    (hex : ∃ b : ℕ, 2 ≤ b ∧ ∃ N, ∀ i < 3, IsPalindromeWithDigits (b+i) L N) :
    ∃ b : ℕ, 2 ≤ b ∧ b ≤ 2*(L+3)+((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2 ∧
      ∃ N, ∀ i < 3, IsPalindromeWithDigits (b+i) L N := by
  classical
  let b := Nat.find hex
  obtain ⟨hb,N,hN⟩ := Nat.find_spec hex
  refine ⟨b,hb,?_,N,hN⟩
  by_contra! hgt
  obtain ⟨b',N',hb',hlt,_,hN'⟩ := descent (b := b) hL (by omega) (by omega) hN
  exact Nat.find_min hex hlt ⟨hb',N',hN'⟩


/-- Infinitely many admissible bases can be detected in one bounded interval. -/
theorem unbounded_iff_window {L : ℕ} (hL : 0 < L) :
    let H := ((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2
    let T := 2*(L+3)+H
    (∀ a : ℕ, ∃ b, a < b ∧ ∃ N, ∀ i < 3, IsPalindromeWithDigits (b+i) L N) ↔
    (∃ b, T < b ∧ b ≤ T+H ∧ ∃ N, ∀ i < 3, IsPalindromeWithDigits (b+i) L N) := by
  classical
  intro H T
  constructor
  · intro hx
    have hz := hx T
    let b := Nat.find hz
    obtain ⟨hb,N,hN⟩ := Nat.find_spec hz
    refine ⟨b,hb,?_,N,hN⟩
    have hgap : 2*(L+3)+((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2 < b := hb
    obtain ⟨b',N',_,hlt,hd,hN'⟩ := descent (b := b) hL (by omega) (by omega) hN
    by_contra! hgt
    exact Nat.find_min hz hlt ⟨by unfold H at hgt; omega, N', hN'⟩
  · rintro ⟨b,hb,_,N,hN⟩ a
    unfold T H at hb
    obtain ⟨p,hp,_,_,hs⟩ := progression (b := b) hL (by omega) (by omega) hN
    have hmul : a+1 ≤ (a+1)*p := Nat.le_mul_of_pos_right _ hp
    exact ⟨b-p+(a+1)*p,by omega,hs (a+1)⟩

/-- Any common multiple of 1,...,H is a period beyond an explicit threshold.
For example one can take D = H!. -/
theorem eventually_periodic {L b D : ℕ} (hL : 0 < L) (hD : 0 < D) :
    let H := ((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2
    let T := 2*(L+3)+H
    (∀ p : ℕ, 0 < p → p ≤ H → p ∣ D) → T+D*H < b →
    ((∃ N, ∀ i < 3, IsPalindromeWithDigits (b+i) L N) ↔
     (∃ N, ∀ i < 3, IsPalindromeWithDigits (b+D+i) L N)) := by
  intro H T hm hb
  have forwards : ∀ a E : ℕ, T < a → D ∣ E →
      (∃ N, ∀ i < 3, IsPalindromeWithDigits (a+i) L N) →
      (∃ N, ∀ i < 3, IsPalindromeWithDigits (a+E+i) L N) := by
    rintro a E ha hd ⟨N,hN⟩
    have ha' : 2*(L+3) + ((2*(4*(L+3)*(L+3)^L)+1)^(L+1))^2 < a := ha
    obtain ⟨p,hp,hp',ha0,hr⟩ := progression (b := a) hL (by omega) (by omega) hN
    obtain ⟨r,he⟩ := dvd_trans (hm p hp hp') hd
    have h := hr (r+1)
    rw [Nat.succ_mul, Nat.mul_comm r p, ← he, show a-p+(E+p) = a+E by omega] at h
    exact h
  constructor
  · exact forwards b D (by omega) (dvd_refl _)
  · rintro ⟨N,hN⟩
    have he : 2*(L+3)+H = T := rfl
    have hh : D*H < b+D-1 := by omega
    obtain ⟨p,hp,hd,hp',_,hr⟩ :=
      progression_mod (b := b+D) hD hL (by omega) hh hN
    change p ≤ D*H at hp'
    obtain ⟨m,hm'⟩ := hr 0
    simp only [zero_mul, Nat.add_zero] at hm'
    have hp0 := Nat.le_of_dvd hp hd
    have hf := forwards (b+D-p) (p-D) (by omega) (Nat.dvd_sub hd (dvd_refl _)) ⟨m,hm'⟩
    rwa [show b+D-p+(p-D) = b by omega] at hf


/- Recover the full palindrome from the two ends and the inner test in
the particular parent step. -/
private lemma outer {q N p A : ℕ} (hq : 2 ≤ q) (hp : 2 ≤ p)
    (hlo : q^(p+1) ≤ N) (hhi : N < q^(p+2))
    (hA : N/q^p = A) (hcon : N ≡ A/q+q*(A%q) [MOD q^2])
    (hinner : ((q.digits N).drop 2 |>.take (p-2)).reverse =
      ((q.digits N).drop 2 |>.take (p-2))) :
    IsPalindromeWithDigits q (p+2) N := by
  have hqp : 0 < q := by omega
  have hpq : 0 < q^p := Nat.pow_pos hqp
  have hlen : (q.digits N).length = p+2 := by
    have ht := (Nat.digits_length_le_iff (k := p+2) hq N).mpr hhi
    have hd : ¬ (q.digits N).length ≤ p+1 :=
      fun h => (Nat.not_lt.mpr hlo) ((Nat.digits_length_le_iff hq N).mp h)
    omega
  have hAA : A < q^2 := by
    rw [← hA, Nat.div_lt_iff_lt_mul hpq, ← pow_add, Nat.add_comm 2]
    exact hhi
  have hd : A/q < q := by rw [Nat.div_lt_iff_lt_mul hqp, ← pow_two]; exact hAA
  have hm := Nat.mod_lt A hqp
  have hl : A/q+q*(A%q) < q^2 := by
    have hu := Nat.mul_le_mul_left q hm
    rw [Nat.mul_succ] at hu
    rw [pow_two]
    omega
  have ht : (q.digits N).take 2 = [A/q,A%q] := by
    refine Nat.ofDigits_inj_of_len_eq hq (by simp [hlen]) ?_ ?_ ?_
    · exact fun _ h => Nat.digits_lt_base hq (List.mem_of_mem_take h)
    · intro d h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption
    · rw [← Nat.self_mod_pow_eq_ofDigits_take 2 N hq]
      simpa only [Nat.ofDigits, Nat.cast_id, Nat.mul_zero, Nat.add_zero] using
        (Eq.trans hcon (Nat.mod_eq_of_lt hl))
  have hu : (q.digits N).drop p = [A%q,A/q] := by
    refine Nat.ofDigits_inj_of_len_eq hq (by simp [hlen]) ?_ ?_ ?_
    · exact fun _ h => Nat.digits_lt_base hq (List.mem_of_mem_drop h)
    · intro d h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption
    · rw [← Nat.self_div_pow_eq_ofDigits_drop p N hq, hA]
      simpa only [Nat.ofDigits, Nat.cast_id, Nat.mul_zero, Nat.add_zero] using
        (Nat.mod_add_div A q).symm
  let ds := (q.digits N).drop 2 |>.take (p-2)
  have hmid : ds.reverse = ds := hinner
  have hsplit : ds ++ (q.digits N).drop p = (q.digits N).drop 2 := by
    have hh := List.take_append_drop (p-2) ((q.digits N).drop 2)
    rwa [List.drop_drop, show 2+(p-2) = p by omega] at hh
  have hfull : q.digits N = [A/q,A%q] ++ ds ++ [A%q,A/q] := by
    rw [← ht, ← hu, List.append_assoc, hsplit, List.take_append_drop]
  refine ⟨hlen, ?_⟩
  rw [hfull]
  simp [hmid, List.reverse_append, List.append_assoc]

private lemma restore {k b x y A D r w : ℕ} (hk : 8 ≤ k) (hb : 2 ≤ b) (hy : y < b+1)
    (hr : r ≡ (Nat.chineseRemainder (OMA.R_oeis_a323742_R1.squares b)
      (A/b+b*(A%b)) (x+(b+1)*y)).val [MOD b^2*(b+1)^2])
    (hc : r ≡ D/(b+2)+(b+2)*(D%(b+2)) [MOD (b+2)^2]) :
    let p := 2*k-1
    let N := r + Nat.lcm (b^2*(b+1)^2) ((b+2)^2)*w
    (b+2)^(2*k) ≤ N → N < b^(2*k+1) →
    N/b^p = A → N/(b+1)^p = (b+1)*x+y → N/(b+2)^p = D →
    (∀ i < 3, let ds := ((b+i).digits N).drop 2 |>.take (2*k-3)
              ds.reverse = ds) →
    ∀ i < 3, IsPalindromeWithDigits (b+i) (2*k+1) N := by
  intro p N hlo hhi ha hm hd hmid
  let m := b^2*(b+1)^2
  let c := (b+2)^2
  have hnr : N ≡ r [MOD Nat.lcm m c] := Nat.add_mul_mod_self_left _ _ _
  have hcomb := (hnr.of_dvd (Nat.dvd_lcm_left m c)).trans hr
  have hcrt := (Nat.chineseRemainder (OMA.R_oeis_a323742_R1.squares b)
    (A/b+b*(A%b)) (x+(b+1)*y)).property
  have ha' := (hcomb.of_dvd (dvd_mul_right _ _)).trans hcrt.1
  have hm' := (hcomb.of_dvd (dvd_mul_left _ _)).trans hcrt.2
  have hd' := (hnr.of_dvd (Nat.dvd_lcm_right m c)).trans hc
  have hrev : ((b+1)*x+y)/(b+1)+(b+1)*(((b+1)*x+y)%(b+1)) = x+(b+1)*y := by
    rw [Nat.add_comm ((b+1)*x), Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  intro i hi
  have hl : (b+i)^(p+1) ≤ N := by
    rw [show p+1 = 2*k by unfold p; omega]
    exact le_trans (Nat.pow_le_pow_left (by omega : b+i ≤ b+2) _) hlo
  have hh : N < (b+i)^(p+2) := by
    rw [show p+2 = 2*k+1 by unfold p; omega]
    exact lt_of_lt_of_le hhi (Nat.pow_le_pow_left (by omega : b ≤ b+i) _)
  have hin := hmid i hi
  dsimp only at hin
  rw [show 2*k-3 = p-2 by unfold p; omega] at hin
  rw [show 2*k+1 = p+2 by unfold p; omega]
  have hp : 2 ≤ p := by unfold p; omega
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · exact outer hb hp hl hh ha ha' hin
  · exact outer (by omega) hp hl hh hm (by rwa [hrev]) hin
  · exact outer (by omega) hp hl hh hd hd' hin

/-- The first eight odd lengths in this step admit one finite search.
A practical way to check them is via the smaller carry lattices. -/
def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k → k ≤ 15 →
    let L := 2*k+1
    let R := 4*(L+3)*(L+3)^L
    ∀ b : ℕ, 2 ≤ b → b ≤ 2*(L+3)+((2*R+1)^(L+1))^2 →
      ¬ ∃ N, ∀ i < 3, IsPalindromeWithDigits (b+i) L N

/-- The remaining lengths, with a finite and explicit base range for each. -/
def H2 : Prop :=
  ∀ k : ℕ, 16 ≤ k →
    let L := 2*k+1
    let R := 4*(L+3)*(L+3)^L
    ∀ b : ℕ, 2 ≤ b → b ≤ 2*(L+3)+((2*R+1)^(L+1))^2 →
      ¬ ∃ N, ∀ i < 3, IsPalindromeWithDigits (b+i) L N

theorem main : H1 → H2 → OMA.R_oeis_a323742_R1.H4 := by
  intro H J k b hk hb B C p d j e t u v _ _ _ _ _ _ x y X0 A D R
    r w _ hr hr' N hN _ _ ha hm hd hinner
  have hy : y < b+1 := Nat.mod_lt _ (by omega)
  have hpal : ∀ i < 3, IsPalindromeWithDigits (b+i) (2*k+1) N :=
    restore (x := x) (A := A) (D := D) (r := r) (w := w) hk hb hy hr hr'
      hN.1 hN.2 ha hm hd hinner
  obtain ⟨b', hb', hcap, h⟩ :=
    small_witness (L := 2*k+1) (by omega) ⟨b, hb, N, hpal⟩
  by_cases h15 : k ≤ 15
  · exact H k hk h15 b' hb' hcap h
  · exact J k (by omega) b' hb' hcap h

end OMA.R_oeis_a323742_R1_H4_R1
