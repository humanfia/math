import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.ZMod.QuotientRing
import Submission.ReducedFractions
import Submission.Sieve

open Set Metric MeasureTheory

open scoped BigOperators ENNReal

namespace Submission.Overlap

noncomputable section

def exactCenters (q : ℕ) (hq : 0 < q) : Finset UnitAddCircle :=
  (AddCircle.finite_setOf_addOrderOf_eq (1 : ℝ) hq).toFinset

lemma mem_exactCenters {q : ℕ} (hq : 0 < q) (y : UnitAddCircle) :
    y ∈ exactCenters q hq ↔ addOrderOf y = q := by
  unfold exactCenters
  rw [Set.Finite.mem_toFinset]
  rfl

lemma card_exactCenters {q : ℕ} (hq : 0 < q) :
    (exactCenters q hq).card = q.totient := by
  let hfinite := AddCircle.finite_setOf_addOrderOf_eq (1 : ℝ) hq
  letI : Fintype ↥({u : AddCircle (1 : ℝ) | addOrderOf u = q}) := hfinite.fintype
  change hfinite.toFinset.card = q.totient
  rw [hfinite.card_toFinset]
  change Fintype.card ↥({u : AddCircle (1 : ℝ) | addOrderOf u = q}) = q.totient
  rw [← Nat.card_eq_fintype_card]
  exact AddCircle.card_addOrderOf_eq_totient (p := (1 : ℝ))

def centerNumerator (q : ℕ) (hq : 0 < q) (y : UnitAddCircle)
    (hy : addOrderOf y = q) : ℕ :=
  (AddCircle.setAddOrderOfEquiv (1 : ℝ) hq ⟨y, hy⟩).1

lemma centerNumerator_lt (q : ℕ) (hq : 0 < q) (y : UnitAddCircle)
    (hy : addOrderOf y = q) :
    centerNumerator q hq y hy < q :=
  (AddCircle.setAddOrderOfEquiv (1 : ℝ) hq ⟨y, hy⟩).2.1

lemma centerNumerator_coprime (q : ℕ) (hq : 0 < q) (y : UnitAddCircle)
    (hy : addOrderOf y = q) :
    (centerNumerator q hq y hy).gcd q = 1 :=
  (AddCircle.setAddOrderOfEquiv (1 : ℝ) hq ⟨y, hy⟩).2.2

lemma center_eq_fraction (q : ℕ) (hq : 0 < q) (y : UnitAddCircle)
    (hy : addOrderOf y = q) :
    y = ↑((centerNumerator q hq y hy : ℝ) / q) := by
  let e := AddCircle.setAddOrderOfEquiv (1 : ℝ) hq
  let u : {u : UnitAddCircle | addOrderOf u = q} := ⟨y, hy⟩
  have h := e.symm_apply_apply u
  have hval := congrArg Subtype.val h
  change (↑((centerNumerator q hq y hy : ℝ) / q * 1) : UnitAddCircle) = y at hval
  simpa using hval.symm

lemma closeCenters_crossDifference_near_period {ε : ℕ → ℝ} {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) {y z : UnitAddCircle}
    (hy : addOrderOf y = q) (hz : addOrderOf z = r)
    (hclose : dist y z < ε q + ε r) :
    ∃ j : ℤ,
      |(((centerNumerator q hq y hy * r : ℕ) : ℤ) -
          ((centerNumerator r hr z hz * q : ℕ) : ℤ)) - j * (q * r : ℕ)| <
        (q * r : ℝ) * (ε q + ε r) := by
  let a := centerNumerator q hq y hy
  let b := centerNumerator r hr z hz
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hrReal : (0 : ℝ) < r := by exact_mod_cast hr
  have hqrReal : (0 : ℝ) < q * r := mul_pos hqReal hrReal
  have hnorm : ‖(((a : ℝ) / q - (b : ℝ) / r : ℝ) : UnitAddCircle)‖ <
      ε q + ε r := by
    calc
      ‖(((a : ℝ) / q - (b : ℝ) / r : ℝ) : UnitAddCircle)‖ = dist y z := by
        rw [center_eq_fraction q hq y hy, center_eq_fraction r hr z hz]
        simp [a, b, dist_eq_norm]
      _ < ε q + ε r := hclose
  rw [UnitAddCircle.norm_eq] at hnorm
  refine ⟨round ((a : ℝ) / q - (b : ℝ) / r), ?_⟩
  have hscaled := mul_lt_mul_of_pos_left hnorm hqrReal
  rw [← abs_of_pos hqrReal, ← abs_mul] at hscaled
  have hcross :
      (q * r : ℝ) *
          ((a : ℝ) / q - (b : ℝ) / r - round ((a : ℝ) / q - (b : ℝ) / r)) =
        (((a * r : ℕ) : ℤ) - ((b * q : ℕ) : ℤ) -
          round ((a : ℝ) / q - (b : ℝ) / r) * (q * r : ℕ) : ℤ) := by
    push_cast
    field_simp
  rw [hcross] at hscaled
  simpa [abs_of_pos hqrReal] using hscaled

def closeCenterPairs (ε : ℕ → ℝ) (q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    Finset (UnitAddCircle × UnitAddCircle) :=
  (exactCenters q hq ×ˢ exactCenters r hr).filter fun yz =>
    dist yz.1 yz.2 < ε q + ε r

lemma mem_closeCenterPairs {ε : ℕ → ℝ} {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (y z : UnitAddCircle) :
    (y, z) ∈ closeCenterPairs ε q r hq hr ↔
      addOrderOf y = q ∧ addOrderOf z = r ∧ dist y z < ε q + ε r := by
  simp only [closeCenterPairs, Finset.mem_filter, Finset.mem_product,
    mem_exactCenters]
  tauto

lemma card_closeCenterPairs_le_totient_mul (ε : ℕ → ℝ) {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) :
    (closeCenterPairs ε q r hq hr).card ≤ q.totient * r.totient := by
  calc
    (closeCenterPairs ε q r hq hr).card ≤
        (exactCenters q hq ×ˢ exactCenters r hr).card := by
      exact Finset.card_filter_le _ _
    _ = (exactCenters q hq).card * (exactCenters r hr).card := Finset.card_product _ _
    _ = q.totient * r.totient := by rw [card_exactCenters hq, card_exactCenters hr]

lemma approxAddOrderOf_eq_biUnion_exactCenters (ε : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    approxAddOrderOf UnitAddCircle q (ε q) =
      ⋃ y ∈ exactCenters q hq, Metric.ball y (ε q) := by
  rw [approxAddOrderOf, thickening_eq_biUnion_ball]
  ext x
  simp only [mem_iUnion, mem_setOf_eq, mem_exactCenters]

lemma intersection_subset_closeCenterPairs (ε : ℕ → ℝ) {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) :
    approxAddOrderOf UnitAddCircle q (ε q) ∩ approxAddOrderOf UnitAddCircle r (ε r) ⊆
      ⋃ yz ∈ closeCenterPairs ε q r hq hr,
        Metric.ball yz.1 (ε q) ∩ Metric.ball yz.2 (ε r) := by
  rw [approxAddOrderOf_eq_biUnion_exactCenters ε hq,
    approxAddOrderOf_eq_biUnion_exactCenters ε hr]
  intro x hx
  simp only [mem_inter_iff, mem_iUnion] at hx ⊢
  obtain ⟨⟨y, hy, hxy⟩, z, hz, hxz⟩ := hx
  have hclose : dist y z < ε q + ε r := by
    have htriangle := dist_triangle y x z
    rw [dist_comm y x] at htriangle
    exact htriangle.trans_lt (add_lt_add (mem_ball.mp hxy) (mem_ball.mp hxz))
  exact ⟨(y, z), (mem_closeCenterPairs hq hr y z).2
    ⟨(mem_exactCenters hq y).1 hy, (mem_exactCenters hr z).1 hz, hclose⟩, hxy, hxz⟩

lemma volume_intersection_le_sum_closeCenterPairs (ε : ℕ → ℝ) {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) :
    volume (approxAddOrderOf UnitAddCircle q (ε q) ∩
      approxAddOrderOf UnitAddCircle r (ε r)) ≤
      ∑ yz ∈ closeCenterPairs ε q r hq hr,
        volume (Metric.ball yz.1 (ε q) ∩ Metric.ball yz.2 (ε r)) := by
  exact (measure_mono (intersection_subset_closeCenterPairs ε hq hr)).trans
    (measure_biUnion_finset_le (closeCenterPairs ε q r hq hr)
      fun yz => Metric.ball yz.1 (ε q) ∩ Metric.ball yz.2 (ε r))

lemma volume_intersection_le_card_closeCenterPairs (ε : ℕ → ℝ) {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) :
    volume (approxAddOrderOf UnitAddCircle q (ε q) ∩
      approxAddOrderOf UnitAddCircle r (ε r)) ≤
      (closeCenterPairs ε q r hq hr).card * ENNReal.ofReal (min 1 (2 * ε q)) := by
  refine (volume_intersection_le_sum_closeCenterPairs ε hq hr).trans ?_
  calc
    ∑ yz ∈ closeCenterPairs ε q r hq hr,
        volume (Metric.ball yz.1 (ε q) ∩ Metric.ball yz.2 (ε r)) ≤
        ∑ _yz ∈ closeCenterPairs ε q r hq hr,
          ENNReal.ofReal (min 1 (2 * ε q)) := by
      apply Finset.sum_le_sum
      intro yz hyz
      exact (measure_mono inter_subset_left).trans_eq
        (by rw [← measure_congr AddCircle.closedBall_ae_eq_ball,
          AddCircle.volume_closedBall])
    _ = (closeCenterPairs ε q r hq hr).card *
        ENNReal.ofReal (min 1 (2 * ε q)) := by
      rw [Finset.sum_const, nsmul_eq_mul]

lemma volume_intersection_le_crude (ε : ℕ → ℝ) {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) :
    volume (approxAddOrderOf UnitAddCircle q (ε q) ∩
      approxAddOrderOf UnitAddCircle r (ε r)) ≤
      (q.totient * r.totient) * ENNReal.ofReal (min 1 (2 * ε q)) := by
  refine (volume_intersection_le_card_closeCenterPairs ε hq hr).trans ?_
  gcongr
  exact_mod_cast card_closeCenterPairs_le_totient_mul ε hq hr

def overlapScale (ε : ℕ → ℝ) (q r : ℕ) : ℝ :=
  max (r * ReducedFractions.ψ ε q) (q * ReducedFractions.ψ ε r)

def reducedKernel (q r : ℕ) : ℕ :=
  q * r / (q.gcd r) ^ 2

lemma gcd_sq_dvd_mul (q r : ℕ) : (q.gcd r) ^ 2 ∣ q * r := by
  rw [pow_two]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left q r) (Nat.gcd_dvd_right q r)

lemma gcd_sq_mul_reducedKernel (q r : ℕ) :
    (q.gcd r) ^ 2 * reducedKernel q r = q * r := by
  exact Nat.mul_div_cancel' (gcd_sq_dvd_mul q r)

lemma reducedKernel_pos {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    0 < reducedKernel q r := by
  have hsq_pos : 0 < (q.gcd r) ^ 2 := pow_pos (Nat.gcd_pos_of_pos_left r hq) _
  have hmul_pos : 0 < q * r := Nat.mul_pos hq hr
  have hid := gcd_sq_mul_reducedKernel q r
  nlinarith

lemma gcd_dvd_crossDifference (q r a b : ℕ) :
    (q.gcd r : ℤ) ∣ (a * r : ℤ) - (b * q : ℤ) := by
  apply dvd_sub
  · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right q r)) a
  · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left q r)) b

def normalizedCrossDifference (q r a b : ℕ) : ℤ :=
  (((a * r : ℕ) : ℤ) - ((b * q : ℕ) : ℤ)) / (q.gcd r : ℤ)

lemma reducedKernel_eq_div_mul_div (q r : ℕ) :
    reducedKernel q r = (q / q.gcd r) * (r / q.gcd r) := by
  rw [reducedKernel, pow_two,
    Nat.div_mul_div_comm (Nat.gcd_dvd_left q r) (Nat.gcd_dvd_right q r)]

lemma normalizedCrossDifference_eq {q r a b : ℕ} (hq : 0 < q) :
    normalizedCrossDifference q r a b =
      ((a * (r / q.gcd r) : ℕ) : ℤ) - ((b * (q / q.gcd r) : ℕ) : ℤ) := by
  have hg : q.gcd r ≠ 0 := (Nat.gcd_pos_of_pos_left r hq).ne'
  apply Int.ediv_eq_of_eq_mul_left (by exact_mod_cast hg)
  push_cast only [Nat.cast_mul]
  have hrCancel : ((q.gcd r : ℤ) * (r / q.gcd r : ℕ)) = r := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)
  have hqCancel : ((q.gcd r : ℤ) * (q / q.gcd r : ℕ)) = q := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)
  rw [← hrCancel, ← hqCancel]
  ring

lemma reducedKernel_coprime_normalizedCrossDifference {q r a b : ℕ}
    (hq : 0 < q) (ha : a.gcd q = 1) (hb : b.gcd r = 1) :
    (reducedKernel q r).Coprime (normalizedCrossDifference q r a b).natAbs := by
  rw [reducedKernel_eq_div_mul_div]
  apply Nat.coprime_of_dvd
  intro p hp hpKernel hpCross
  rw [normalizedCrossDifference_eq hq] at hpCross
  have hpCrossInt : (p : ℤ) ∣
      ((a * (r / q.gcd r) : ℕ) : ℤ) - ((b * (q / q.gcd r) : ℕ) : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using hpCross
  rw [hp.dvd_mul] at hpKernel
  rcases hpKernel with hpq | hpr
  · have hpQ : p ∣ q := hpq.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q r))
    have hpa : ¬p ∣ a := by
      intro hpa
      exact hp.not_dvd_one (ha ▸ Nat.dvd_gcd hpa hpQ)
    have hprNot : ¬p ∣ r / q.gcd r := by
      intro hpr
      have hcop : (q / q.gcd r).Coprime (r / q.gcd r) :=
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left r hq)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq hpr)
    have hpLeftNot : ¬(p : ℤ) ∣ ((a * (r / q.gcd r) : ℕ) : ℤ) := by
      norm_cast
      simp [hp.dvd_mul, hpa, hprNot]
    apply hpLeftNot
    have hpRight : (p : ℤ) ∣ ((b * (q / q.gcd r) : ℕ) : ℤ) := by
      norm_cast
      exact dvd_mul_of_dvd_right hpq b
    simpa only [sub_add_cancel] using dvd_add hpCrossInt hpRight
  · have hpR : p ∣ r := hpr.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q r))
    have hpb : ¬p ∣ b := by
      intro hpb
      exact hp.not_dvd_one (hb ▸ Nat.dvd_gcd hpb hpR)
    have hpqNot : ¬p ∣ q / q.gcd r := by
      intro hpq
      have hcop : (q / q.gcd r).Coprime (r / q.gcd r) :=
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left r hq)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq hpr)
    have hpRightNot : ¬(p : ℤ) ∣ ((b * (q / q.gcd r) : ℕ) : ℤ) := by
      norm_cast
      simp [hp.dvd_mul, hpb, hpqNot]
    apply hpRightNot
    have hpLeft : (p : ℤ) ∣ ((a * (r / q.gcd r) : ℕ) : ℤ) := by
      norm_cast
      exact dvd_mul_of_dvd_right hpr a
    have hpdvd := dvd_sub hpLeft hpCrossInt
    rw [sub_sub_cancel] at hpdvd
    exact hpdvd


lemma isUnit_zmod_primePow_iff_cast_ne_zero {p e : ℕ} (hp : p.Prime) (he : 0 < e) (x : ZMod (p ^ e)) :
    IsUnit x ↔ (ZMod.cast x : ZMod p) ≠ 0 := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff he, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rw [ZMod.cast_natCast (dvd_pow_self p he.ne')]
  exact not_congr (ZMod.natCast_eq_zero_iff x.val p).symm

noncomputable def addHomFiberEquivKer {A B : Type*} [AddGroup A] [AddGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (y : B) :
    {x : A // f x = y} ≃ f.ker := by
  let x0 : A := Classical.choose (hf y)
  have hx0 : f x0 = y := Classical.choose_spec (hf y)
  exact
    { toFun := fun x => ⟨x.1 - x0, by simp [x.2, hx0]⟩
      invFun := fun k => ⟨k.1 + x0, by rw [map_add, k.2, hx0, zero_add]⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro k; apply Subtype.ext; simp }

lemma castFiber_card_primePow {p e : ℕ} (hp : p.Prime) (he : 0 < e) (y : ZMod p) :
    Nat.card {x : ZMod (p ^ e) // ZMod.cast x = y} = p ^ (e - 1) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)).toAddMonoidHom
  have hf : Function.Surjective f := ZMod.castHom_surjective (dvd_pow_self p he.ne')
  have hmul := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, (AddMonoidHom.range_eq_top.mpr hf), AddSubgroup.card_top] at hmul
  have hcardp : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hcardpow : Nat.card (ZMod (p ^ e)) = p ^ e := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcardp, hcardpow] at hmul
  have hker : Nat.card f.ker = p ^ (e - 1) := by
    cases e with
    | zero => simp at he
    | succ k =>
      rw [Nat.succ_sub_one]
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      exact hmul.trans (pow_succ p k)
  change Nat.card {x : ZMod (p ^ e) // f x = y} = _
  calc
    Nat.card {x : ZMod (p ^ e) // f x = y} =
        Nat.card f.ker := Nat.card_congr (addHomFiberEquivKer f hf y)
    _ = _ := hker

noncomputable def preimageSubtypeEquivSigma {A B : Type*} (f : A → B) (P : B → Prop) :
    {x : A // P (f x)} ≃ Σ y : {y : B // P y}, {x : A // f x = y.1} where
  toFun x := ⟨⟨f x, x.2⟩, ⟨x.1, rfl⟩⟩
  invFun x := ⟨x.2.1, x.2.2.symm ▸ x.1.2⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by rcases x with ⟨⟨y, hy⟩, ⟨x, hx⟩⟩; cases hx; rfl

lemma castPreimage_card_primePow {p e : ℕ} (hp : p.Prime) (he : 0 < e) (P : ZMod p → Prop) :
    Nat.card {x : ZMod (p ^ e) // P (ZMod.cast x)} =
      p ^ (e - 1) * Nat.card {y : ZMod p // P y} := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI := Fintype.ofFinite {y : ZMod p // P y}
  calc
    Nat.card {x : ZMod (p ^ e) // P (ZMod.cast x)} =
        Nat.card (Σ y : {y : ZMod p // P y},
          {x : ZMod (p ^ e) // ZMod.cast x = y.1}) :=
      Nat.card_congr (preimageSubtypeEquivSigma ZMod.cast P)
    _ = ∑ y : {y : ZMod p // P y},
        Nat.card {x : ZMod (p ^ e) // ZMod.cast x = y.1} := Nat.card_sigma
    _ = ∑ _y : {y : ZMod p // P y}, p ^ (e - 1) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact castFiber_card_primePow hp he y
    _ = p ^ (e - 1) * Nat.card {y : ZMod p // P y} := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
      exact mul_comm _ _

lemma card_subtype_le_sub_one {α : Type*} [Fintype α]
    (P : α → Prop) (x : α) (hx : ¬ P x) :
    Nat.card {y : α // P y} ≤ Fintype.card α - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    (Finset.univ.filter P).card ≤ (Finset.univ.erase x).card := by
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Finset.mem_erase]
      exact ⟨fun h => hx (h ▸ hy), Finset.mem_univ y⟩
    _ = Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]

lemma card_subtype_le_sub_two {α : Type*} [Fintype α]
    (P : α → Prop) (x y : α) (hxy : x ≠ y) (hx : ¬ P x) (hy : ¬ P y) :
    Nat.card {z : α // P z} ≤ Fintype.card α - 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    (Finset.univ.filter P).card ≤ ((Finset.univ.erase x).erase y).card := by
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => hy (h ▸ hz), fun h => hx (h ▸ hz), Finset.mem_univ z⟩
    _ = Fintype.card α - 2 := by
      have hyMem : y ∈ Finset.univ.erase x := by simp [hxy.symm]
      rw [Finset.card_erase_of_mem hyMem,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      omega

def affineUnitResidues (g Q R A B : ℕ) :=
  {t : ZMod g //
    IsUnit ((A : ZMod g) + t * Q) ∧ IsUnit ((B : ZMod g) + t * R)}

lemma affine_base_card_le_pred {p Q R A B : ℕ} (hp : p.Prime)
    (hQR : Q.Coprime R) :
    Nat.card (affineUnitResidues p Q R A B) ≤ p - 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  by_cases hQ : (Q : ZMod p) = 0
  · have hR : (R : ZMod p) ≠ 0 := by
      intro hR
      have hpQ : p ∣ Q := (ZMod.natCast_eq_zero_iff Q p).mp hQ
      have hpR : p ∣ R := (ZMod.natCast_eq_zero_iff R p).mp hR
      exact hp.not_dvd_one (hQR.gcd_eq_one ▸ Nat.dvd_gcd hpQ hpR)
    let root : ZMod p := -(B : ZMod p) / (R : ZMod p)
    have hbad : ¬(IsUnit ((A : ZMod p) + root * Q) ∧
        IsUnit ((B : ZMod p) + root * R)) := by
      simp only [not_and_or]
      right
      rw [isUnit_iff_ne_zero]
      simp [root, hR]
    simpa [affineUnitResidues, ZMod.card] using
      (card_subtype_le_sub_one
        (fun t : ZMod p =>
          IsUnit ((A : ZMod p) + t * Q) ∧ IsUnit ((B : ZMod p) + t * R)) root hbad)
  · let root : ZMod p := -(A : ZMod p) / (Q : ZMod p)
    have hbad : ¬(IsUnit ((A : ZMod p) + root * Q) ∧
        IsUnit ((B : ZMod p) + root * R)) := by
      simp only [not_and_or]
      left
      rw [isUnit_iff_ne_zero]
      simp [root, hQ]
    simpa [affineUnitResidues, ZMod.card] using
      (card_subtype_le_sub_one
        (fun t : ZMod p =>
          IsUnit ((A : ZMod p) + t * Q) ∧ IsUnit ((B : ZMod p) + t * R)) root hbad)

lemma affine_base_card_le_pred_pred {p Q R A B c : ℕ} (hp : p.Prime)
    (hpK : ¬p ∣ Q * R) (hpc : ¬p ∣ c)
    (hrel : (A : ZMod p) * R - (B : ZMod p) * Q = c) :
    Nat.card (affineUnitResidues p Q R A B) ≤ p - 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hQ : (Q : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hpQ => hpK (dvd_mul_of_dvd_left hpQ R)
  have hR : (R : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hpR => hpK (dvd_mul_of_dvd_right hpR Q)
  let rootA : ZMod p := -(A : ZMod p) / (Q : ZMod p)
  let rootB : ZMod p := -(B : ZMod p) / (R : ZMod p)
  have hrootA : (A : ZMod p) + rootA * Q = 0 := by simp [rootA, hQ]
  have hrootB : (B : ZMod p) + rootB * R = 0 := by simp [rootB, hR]
  have hroots : rootA ≠ rootB := by
    intro heq
    have hrootB' : (B : ZMod p) + rootA * R = 0 := by simpa [heq] using hrootB
    have hc0 : (c : ZMod p) = 0 := by
      calc
        (c : ZMod p) = (A : ZMod p) * R - (B : ZMod p) * Q := hrel.symm
        _ = ((A : ZMod p) + rootA * Q) * R -
            ((B : ZMod p) + rootA * R) * Q := by ring
        _ = 0 := by rw [hrootA, hrootB']; ring
    exact hpc ((ZMod.natCast_eq_zero_iff c p).mp hc0)
  have hbadA : ¬(IsUnit ((A : ZMod p) + rootA * Q) ∧
      IsUnit ((B : ZMod p) + rootA * R)) := by simp [hrootA]
  have hbadB : ¬(IsUnit ((A : ZMod p) + rootB * Q) ∧
      IsUnit ((B : ZMod p) + rootB * R)) := by simp [hrootB]
  simpa [affineUnitResidues, ZMod.card] using
    (card_subtype_le_sub_two
      (fun t : ZMod p =>
        IsUnit ((A : ZMod p) + t * Q) ∧ IsUnit ((B : ZMod p) + t * R))
      rootA rootB hroots hbadA hbadB)

lemma affine_primePower_card_eq {p e Q R A B : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.card (affineUnitResidues (p ^ e) Q R A B) =
      p ^ (e - 1) * Nat.card (affineUnitResidues p Q R A B) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let hdiv : p ∣ p ^ e := dvd_pow_self p he.ne'
  let P : ZMod p → Prop := fun t =>
    IsUnit ((A : ZMod p) + t * Q) ∧ IsUnit ((B : ZMod p) + t * R)
  have hequiv : affineUnitResidues (p ^ e) Q R A B ≃
      {t : ZMod (p ^ e) // P (ZMod.cast t)} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun t => by
      rw [isUnit_zmod_primePow_iff_cast_ne_zero hp he, isUnit_zmod_primePow_iff_cast_ne_zero hp he]
      simp only [P, Equiv.refl_apply, ZMod.cast_add hdiv, ZMod.cast_mul hdiv,
        ZMod.cast_natCast hdiv]
      simp only [isUnit_iff_ne_zero]
  calc
    Nat.card (affineUnitResidues (p ^ e) Q R A B) =
        Nat.card {t : ZMod (p ^ e) // P (ZMod.cast t)} := Nat.card_congr hequiv
    _ = p ^ (e - 1) * Nat.card {t : ZMod p // P t} := castPreimage_card_primePow hp he P
    _ = _ := rfl

lemma affine_primePower_card_le {p e Q R A B c : ℕ} (hp : p.Prime) (he : 0 < e)
    (hQR : Q.Coprime R)
    (hrel : (A : ZMod p) * R - (B : ZMod p) * Q = c) :
    Nat.card (affineUnitResidues (p ^ e) Q R A B) ≤
      p ^ (e - 1) *
        (if p ∣ Q * R ∨ p ∣ c then p - 1 else p - 2) := by
  rw [affine_primePower_card_eq hp he]
  gcongr
  split_ifs with h
  · exact affine_base_card_le_pred hp hQR
  · push Not at h
    exact affine_base_card_le_pred_pred hp h.1 h.2 hrel
noncomputable def affineUnitResiduesEquivPi {g Q R A B : ℕ} (hg : g ≠ 0) :
    affineUnitResidues g Q R A B ≃
      ∀ p : g.primeFactors,
        affineUnitResidues (p.1 ^ g.factorization p.1) Q R A B := by
  let e := ZMod.equivPi g hg
  let component := fun p : g.primeFactors =>
    (Pi.evalRingHom (fun p : g.primeFactors => ZMod (p.1 ^ g.factorization p.1)) p).comp
      e.toRingHom
  exact
    { toFun := fun t p => ⟨e t.1 p, by
        constructor
        · change IsUnit ((A : ZMod (p.1 ^ g.factorization p.1)) +
              e.toRingHom t.1 p * Q)
          have h := t.2.1.map (component p)
          simpa only [map_add, map_mul, map_natCast, component, RingHom.coe_comp, Function.comp_apply, Pi.evalRingHom_apply, RingEquiv.coe_toRingHom] using h
        · change IsUnit ((B : ZMod (p.1 ^ g.factorization p.1)) +
              e.toRingHom t.1 p * R)
          have h := t.2.2.map (component p)
          simpa only [map_add, map_mul, map_natCast, component, RingHom.coe_comp, Function.comp_apply, Pi.evalRingHom_apply, RingEquiv.coe_toRingHom] using h⟩
      invFun := fun f => ⟨e.symm (fun p => (f p).1), by
        constructor
        · have hpi : IsUnit (fun p =>
              (A : ZMod (p.1 ^ g.factorization p.1)) + (f p).1 * Q) :=
            Pi.isUnit_iff.mpr fun p => (f p).2.1
          have hmap : e ((A : ZMod g) + e.symm (fun p => (f p).1) * Q) =
              fun p => (A : ZMod (p.1 ^ g.factorization p.1)) + (f p).1 * Q := by
            ext p
            simp [e.apply_symm_apply]
          have hu : IsUnit (e ((A : ZMod g) + e.symm (fun p => (f p).1) * Q)) :=
            hmap.symm ▸ hpi
          simpa using hu.map e.symm.toRingHom
        · have hpi : IsUnit (fun p =>
              (B : ZMod (p.1 ^ g.factorization p.1)) + (f p).1 * R) :=
            Pi.isUnit_iff.mpr fun p => (f p).2.2
          have hmap : e ((B : ZMod g) + e.symm (fun p => (f p).1) * R) =
              fun p => (B : ZMod (p.1 ^ g.factorization p.1)) + (f p).1 * R := by
            ext p
            simp [e.apply_symm_apply]
          have hu : IsUnit (e ((B : ZMod g) + e.symm (fun p => (f p).1) * R)) :=
            hmap.symm ▸ hpi
          simpa using hu.map e.symm.toRingHom⟩
      left_inv := by
        intro t
        apply Subtype.ext
        exact e.symm_apply_apply t.1
      right_inv := by
        intro f
        funext p
        apply Subtype.ext
        exact congrFun (e.apply_symm_apply (fun p => (f p).1)) p }

lemma affineUnitResidues_card_eq_prod {g Q R A B : ℕ} (hg : g ≠ 0) :
  Nat.card (affineUnitResidues g Q R A B) =
    ∏ p : g.primeFactors,
      Nat.card (affineUnitResidues (p.1 ^ g.factorization p.1) Q R A B) := by
  rw [Nat.card_congr (affineUnitResiduesEquivPi (Q:=Q) (R:=R) (A:=A) (B:=B) hg), Nat.card_pi]

lemma affine_card_le_prod {g Q R A B c : ℕ} (hg : g ≠ 0) (hQR : Q.Coprime R)
    (hrel : (A : ZMod g) * R - (B : ZMod g) * Q = c) :
    Nat.card (affineUnitResidues g Q R A B) ≤
      ∏ p : g.primeFactors,
        p.1 ^ (g.factorization p.1 - 1) *
          (if p.1 ∣ Q * R ∨ p.1 ∣ c then p.1 - 1 else p.1 - 2) := by
  rw [affineUnitResidues_card_eq_prod hg]
  apply Finset.prod_le_prod₀
  · intro p hpMem
    positivity
  intro p hpMem
  have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  have he : 0 < g.factorization p.1 := hp.factorization_pos_of_dvd hg
    (Nat.dvd_of_mem_primeFactors p.2)
  have hpow : p.1 ^ g.factorization p.1 ∣ g :=
    (hp.pow_dvd_iff_le_factorization hg).2 le_rfl
  have hrelp := congrArg
    (ZMod.castHom hpow (ZMod (p.1 ^ g.factorization p.1))) hrel
  have hrelPrime : (A : ZMod p.1) * R - (B : ZMod p.1) * Q = c := by
    have hcast := congrArg
      (ZMod.castHom (dvd_pow_self p.1 he.ne') (ZMod p.1)) hrelp
    simpa only [map_sub, map_mul, map_natCast] using hcast
  exact affine_primePower_card_le hp he hQR hrelPrime

noncomputable def localAffineMajorant (p e K c : ℕ) : ℝ :=
  (p ^ e : ℕ) * (1 - 1 / (p : ℝ)) ^ 2 *
    (if p ∣ K then (p : ℝ) / (p - 1 : ℕ) else 1) *
    (if p ∣ c then (p : ℝ) / (p - 1 : ℕ) else 1)

lemma cast_localAffineCount_le_majorant {p e K c : ℕ} (hp : p.Prime) (he : 0 < e) :
    ((p ^ (e - 1) * (if p ∣ K ∨ p ∣ c then p - 1 else p - 2) : ℕ) : ℝ) ≤
      localAffineMajorant p e K c := by
  have hpPos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpSub : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hpowNat : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    rw [pow_succ]
  have hpowReal : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * p := by
    exact_mod_cast hpowNat
  have hratio : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by
    field_simp
  have hpowNonneg : 0 ≤ (p : ℝ) ^ (e - 1) := by positivity
  by_cases hpK : p ∣ K <;> by_cases hpc : p ∣ c
  · simp only [hpK, hpc, or_self, ↓reduceIte, localAffineMajorant]
    push_cast
    rw [hpowReal, hratio, Nat.cast_sub hp.one_le]
    norm_num
    field_simp [hpSub]
    rw [mul_div_cancel_right₀ _ hpSub]
    nlinarith
  · simp only [hpK, hpc, or_false, ↓reduceIte, localAffineMajorant]
    push_cast
    rw [hpowReal, hratio, Nat.cast_sub hp.one_le]
    norm_num
    field_simp [hpSub]
    nlinarith
  · simp only [hpK, hpc, false_or, ↓reduceIte, localAffineMajorant]
    push_cast
    rw [hpowReal, hratio, Nat.cast_sub hp.one_le]
    norm_num
    field_simp [hpSub]
    nlinarith
  · simp only [hpK, hpc, or_self, ↓reduceIte, localAffineMajorant]
    push_cast
    rw [hpowReal, hratio, Nat.cast_sub hp.two_le]
    norm_num
    field_simp [hpSub]
    nlinarith

lemma prod_localAffineMajorant (g K c : ℕ) (hg : g ≠ 0) :
    (∏ p : g.primeFactors,
      localAffineMajorant p.1 (g.factorization p.1) K c) =
      ((g.totient : ℝ) ^ 2 / g) * Submission.Sieve.gcdPrimeWeight g K *
        Submission.Sieve.gcdPrimeWeight g c := by
  let s := g.primeFactors
  have hcoe :
      (∏ p : g.primeFactors,
        localAffineMajorant p.1 (g.factorization p.1) K c) =
        ∏ p ∈ s, localAffineMajorant p (g.factorization p) K c := by
    exact (Finset.prod_coe_sort g.primeFactors
      (fun p => localAffineMajorant p (g.factorization p) K c))
  rw [hcoe]
  let powPart : ℕ → ℝ := fun p => (p ^ g.factorization p : ℕ)
  let ratioPart : ℕ → ℝ := fun p => (1 - 1 / (p : ℝ)) ^ 2
  let kernelPart : ℕ → ℝ := fun p =>
    if p ∣ K then (p : ℝ) / (p - 1 : ℕ) else 1
  let crossPart : ℕ → ℝ := fun p =>
    if p ∣ c then (p : ℝ) / (p - 1 : ℕ) else 1
  have hsplit :
      (∏ p ∈ s, localAffineMajorant p (g.factorization p) K c) =
        (∏ p ∈ s, powPart p) * (∏ p ∈ s, ratioPart p) *
          (∏ p ∈ s, kernelPart p) * (∏ p ∈ s, crossPart p) := by
    simp only [localAffineMajorant, powPart, ratioPart, kernelPart, crossPart]
    simp_rw [Finset.prod_mul_distrib]
  rw [hsplit]
  have hpow : (∏ p ∈ s, powPart p) = (g : ℝ) := by
    have hnat := Nat.prod_primeFactors_pow_factorization hg
    dsimp only [s, powPart]
    exact_mod_cast hnat.symm
  have hratio : (∏ p ∈ s, ratioPart p) = ((g.totient : ℝ) / g) ^ 2 := by
    dsimp only [s, ratioPart]
    simp_rw [pow_two, Finset.prod_mul_distrib]
    rw [← Submission.Sieve.totient_ratio_eq_primeFactors g hg]
  have hkernel : (∏ p ∈ s, kernelPart p) =
      Submission.Sieve.gcdPrimeWeight g K := by
    rw [Submission.Sieve.gcdPrimeWeight, Finset.prod_filter]
  have hcross : (∏ p ∈ s, crossPart p) =
      Submission.Sieve.gcdPrimeWeight g c := by
    rw [Submission.Sieve.gcdPrimeWeight, Finset.prod_filter]
  rw [hpow, hratio, hkernel, hcross]
  have hgReal : (g : ℝ) ≠ 0 := by exact_mod_cast hg
  field_simp

theorem affineUnitResidues_card_le {g Q R A B c : ℕ} (hg : g ≠ 0)
    (hQR : Q.Coprime R)
    (hrel : (A : ZMod g) * R - (B : ZMod g) * Q = c) :
    (Nat.card (affineUnitResidues g Q R A B) : ℝ) ≤
      ((g.totient : ℝ) ^ 2 / g) * Submission.Sieve.gcdPrimeWeight g (Q * R) *
        Submission.Sieve.gcdPrimeWeight g c := by
  have hnat := affine_card_le_prod hg hQR hrel
  calc
    (Nat.card (affineUnitResidues g Q R A B) : ℝ) ≤
        ((∏ p : g.primeFactors,
          p.1 ^ (g.factorization p.1 - 1) *
            (if p.1 ∣ Q * R ∨ p.1 ∣ c then p.1 - 1 else p.1 - 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    _ = ∏ p : g.primeFactors,
        ((p.1 ^ (g.factorization p.1 - 1) *
          (if p.1 ∣ Q * R ∨ p.1 ∣ c then p.1 - 1 else p.1 - 2) : ℕ) : ℝ) := by
      push_cast
      rfl
    _ ≤ ∏ p : g.primeFactors,
        localAffineMajorant p.1 (g.factorization p.1) (Q * R) c := by
      apply Finset.prod_le_prod₀
      · intro p hpMem
        positivity
      intro p hpMem
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have he : 0 < g.factorization p.1 := hp.factorization_pos_of_dvd hg
        (Nat.dvd_of_mem_primeFactors p.2)
      exact cast_localAffineCount_le_majorant hp he
    _ = _ := prod_localAffineMajorant g (Q * R) c hg

def numeratorResidueFiber (g Q R A B : ℕ) :=
  {ab : Fin (g * Q) × Fin (g * R) //
    ab.1.1.Coprime (g * Q) ∧ ab.2.1.Coprime (g * R) ∧
      ab.1.1 * R + B * Q ≡ A * R + ab.2.1 * Q [MOD g * Q * R]}

def fiberParameter (g Q A a : ℕ) : ZMod g :=
  ((a + g * Q - A) / Q : ℕ)

lemma fiber_first_mod {g Q R A B : ℕ} (hQR : Q.Coprime R)
    (x : numeratorResidueFiber g Q R A B) : x.1.1.1 ≡ A [MOD Q] := by
  have hQdvd : Q ∣ g * Q * R := by exact dvd_mul_of_dvd_left (dvd_mul_left Q g) R
  have hq := x.2.2.2.of_dvd hQdvd
  have hmul : x.1.1.1 * R ≡ A * R [MOD Q] := by
    simpa [Nat.ModEq] using hq
  exact Nat.ModEq.cancel_right_of_coprime hQR.gcd_eq_one hmul

lemma fiber_second_mod {g Q R A B : ℕ} (hQR : Q.Coprime R)
    (x : numeratorResidueFiber g Q R A B) : x.1.2.1 ≡ B [MOD R] := by
  have hRdvd : R ∣ g * Q * R := dvd_mul_left R (g * Q)
  have hr := x.2.2.2.of_dvd hRdvd
  have hmul : B * Q ≡ x.1.2.1 * Q [MOD R] := by
    simpa [Nat.ModEq] using hr
  exact (Nat.ModEq.cancel_right_of_coprime hQR.symm.gcd_eq_one hmul).symm

lemma fiberParameter_mul_add {g Q R A B : ℕ} (_hg : 0 < g) (_hQ : 0 < Q)
    (hQR : Q.Coprime R) (hA : A < g * Q)
    (x : numeratorResidueFiber g Q R A B) :
    A + ((x.1.1.1 + g * Q - A) / Q) * Q = x.1.1.1 + g * Q := by
  have hAle : A ≤ x.1.1.1 + g * Q := by omega
  have hqDvd : Q ∣ g * Q := dvd_mul_left Q g
  have hperiod : A ≡ x.1.1.1 + g * Q [MOD Q] := by
    have hzero : 0 ≡ g * Q [MOD Q] := (Nat.modEq_zero_iff_dvd.mpr hqDvd).symm
    simpa using (fiber_first_mod hQR x).symm.add hzero
  have hdvd : Q ∣ x.1.1.1 + g * Q - A :=
    (Nat.modEq_iff_dvd' hAle).mp hperiod
  rw [Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hAle]

lemma fiberParameter_second_mul_add {g Q R A B : ℕ} (_hg : 0 < g) (_hR : 0 < R)
    (hQR : Q.Coprime R) (hB : B < g * R)
    (x : numeratorResidueFiber g Q R A B) :
    B + ((x.1.2.1 + g * R - B) / R) * R = x.1.2.1 + g * R := by
  have hBle : B ≤ x.1.2.1 + g * R := by omega
  have hrDvd : R ∣ g * R := dvd_mul_left R g
  have hperiod : B ≡ x.1.2.1 + g * R [MOD R] := by
    have hzero : 0 ≡ g * R [MOD R] := (Nat.modEq_zero_iff_dvd.mpr hrDvd).symm
    simpa using (fiber_second_mod hQR x).symm.add hzero
  have hdvd : R ∣ x.1.2.1 + g * R - B :=
    (Nat.modEq_iff_dvd' hBle).mp hperiod
  rw [Nat.div_mul_cancel hdvd, Nat.add_sub_of_le hBle]

lemma fiber_parameters_modEq {g Q R A B : ℕ} (hg : 0 < g) (hQ : 0 < Q)
    (hR : 0 < R) (hQR : Q.Coprime R) (hA : A < g * Q) (hB : B < g * R)
    (x : numeratorResidueFiber g Q R A B) :
    (x.1.1.1 + g * Q - A) / Q ≡
      (x.1.2.1 + g * R - B) / R [MOD g] := by
  let ta := (x.1.1.1 + g * Q - A) / Q
  let tb := (x.1.2.1 + g * R - B) / R
  have hta : A + ta * Q = x.1.1.1 + g * Q :=
    fiberParameter_mul_add hg hQ hQR hA x
  have htb : B + tb * R = x.1.2.1 + g * R :=
    fiberParameter_second_mul_add hg hR hQR hB x
  have hshift : g * Q * R = g * R * Q := by ring
  have hcrossShift := x.2.2.2.add
    (show g * Q * R ≡ g * R * Q [MOD g * Q * R] from hshift ▸ Nat.ModEq.rfl)
  have hexpanded :
      A * R + B * Q + ta * Q * R ≡
        A * R + B * Q + tb * R * Q [MOD g * Q * R] := by
    calc
      A * R + B * Q + ta * Q * R =
          (A + ta * Q) * R + B * Q := by ring
      _ = (x.1.1.1 + g * Q) * R + B * Q := by rw [hta]
      _ = (x.1.1.1 * R + B * Q) + g * Q * R := by ring
      _ ≡ (A * R + x.1.2.1 * Q) + g * R * Q [MOD g * Q * R] := hcrossShift
      _ = A * R + (x.1.2.1 + g * R) * Q := by ring
      _ = A * R + (B + tb * R) * Q := by rw [htb]
      _ = A * R + B * Q + tb * R * Q := by ring
  have hmul : ta * (Q * R) ≡ tb * (Q * R) [MOD g * (Q * R)] := by
    have hcancel := Nat.ModEq.rfl.add_left_cancel hexpanded
    simpa [mul_assoc, mul_comm, mul_left_comm] using hcancel
  exact Nat.ModEq.mul_right_cancel' (mul_ne_zero hQ.ne' hR.ne') hmul

lemma fiberParameter_mem {g Q R A B : ℕ} (hg : 0 < g) (hQ : 0 < Q)
    (hR : 0 < R) (hQR : Q.Coprime R) (hA : A < g * Q) (hB : B < g * R)
    (x : numeratorResidueFiber g Q R A B) :
    IsUnit ((A : ZMod g) + fiberParameter g Q A x.1.1.1 * Q) ∧
      IsUnit ((B : ZMod g) + fiberParameter g Q A x.1.1.1 * R) := by
  let ta := (x.1.1.1 + g * Q - A) / Q
  let tb := (x.1.2.1 + g * R - B) / R
  have hta : A + ta * Q = x.1.1.1 + g * Q :=
    fiberParameter_mul_add hg hQ hQR hA x
  have htb : B + tb * R = x.1.2.1 + g * R :=
    fiberParameter_second_mul_add hg hR hQR hB x
  have hparams := fiber_parameters_modEq hg hQ hR hQR hA hB x
  constructor
  · rw [show fiberParameter g Q A x.1.1.1 = (ta : ZMod g) by rfl]
    have hcast : (A : ZMod g) + (ta : ZMod g) * Q = (A + ta * Q : ℕ) := by
      push_cast
      rfl
    rw [hcast, ZMod.isUnit_iff_coprime]
    have hcop : x.1.1.1.Coprime g := x.2.1.of_dvd_right (dvd_mul_right g Q)
    have hsum : (x.1.1.1 + g * Q).Coprime g := by
      rwa [Nat.coprime_add_mul_left_left]
    simpa [hta] using hsum
  · rw [show fiberParameter g Q A x.1.1.1 = (ta : ZMod g) by rfl]
    have htEq : (ta : ZMod g) = tb :=
      (ZMod.natCast_eq_natCast_iff ta tb g).2 hparams
    rw [htEq]
    have hcast : (B : ZMod g) + (tb : ZMod g) * R = (B + tb * R : ℕ) := by
      push_cast
      rfl
    rw [hcast, ZMod.isUnit_iff_coprime]
    have hcop : x.1.2.1.Coprime g := x.2.2.1.of_dvd_right (dvd_mul_right g R)
    have hsum : (x.1.2.1 + g * R).Coprime g := by
      rwa [Nat.coprime_add_mul_left_left]
    simpa [htb] using hsum

noncomputable def fiberToAffine {g Q R A B : ℕ} (hg : 0 < g) (hQ : 0 < Q)
    (hR : 0 < R) (hQR : Q.Coprime R) (hA : A < g * Q) (hB : B < g * R) :
    numeratorResidueFiber g Q R A B → affineUnitResidues g Q R A B := fun x =>
  ⟨fiberParameter g Q A x.1.1.1, fiberParameter_mem hg hQ hR hQR hA hB x⟩

lemma fiberToAffine_injective {g Q R A B : ℕ} (hg : 0 < g) (hQ : 0 < Q)
    (hR : 0 < R) (hQR : Q.Coprime R) (hA : A < g * Q) (hB : B < g * R) :
    Function.Injective (fiberToAffine hg hQ hR hQR hA hB) := by
  intro x y hxy
  have htZ : fiberParameter g Q A x.1.1.1 = fiberParameter g Q A y.1.1.1 :=
    congrArg Subtype.val hxy
  let tx := (x.1.1.1 + g * Q - A) / Q
  let ty := (y.1.1.1 + g * Q - A) / Q
  have ht : tx ≡ ty [MOD g] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    exact htZ
  have htx := fiberParameter_mul_add hg hQ hQR hA x
  have hty := fiberParameter_mul_add hg hQ hQR hA y
  have haMod : x.1.1.1 ≡ y.1.1.1 [MOD g * Q] := by
    have hmul := ht.mul_right' Q
    have hadd := hmul.add_left A
    dsimp only [tx, ty] at hadd
    rw [htx, hty] at hadd
    exact Nat.ModEq.rfl.add_right_cancel hadd
  have ha : x.1.1.1 = y.1.1.1 :=
    haMod.eq_of_lt_of_lt x.1.1.2 y.1.1.2
  have hcrossY :
      x.1.1.1 * R + B * Q ≡ A * R + y.1.2.1 * Q [MOD g * Q * R] := by
    simpa [ha] using y.2.2.2
  have hbCross : A * R + x.1.2.1 * Q ≡
      A * R + y.1.2.1 * Q [MOD g * Q * R] := x.2.2.2.symm.trans hcrossY
  have hbMul := Nat.ModEq.rfl.add_left_cancel hbCross
  have hbMod : x.1.2.1 ≡ y.1.2.1 [MOD g * R] := by
    apply Nat.ModEq.mul_right_cancel' hQ.ne'
    simpa [mul_assoc, mul_comm, mul_left_comm] using hbMul
  have hb : x.1.2.1 = y.1.2.1 :=
    hbMod.eq_of_lt_of_lt x.1.2.2 y.1.2.2
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · exact ha
  · exact hb

lemma numeratorResidueFiber_card_le {g Q R A B : ℕ} (hg : 0 < g) (hQ : 0 < Q)
    (hR : 0 < R) (hQR : Q.Coprime R) (hA : A < g * Q) (hB : B < g * R) :
    Nat.card (numeratorResidueFiber g Q R A B) ≤
      Nat.card (affineUnitResidues g Q R A B) := by
  letI : NeZero g := ⟨hg.ne'⟩
  letI : Finite (affineUnitResidues g Q R A B) :=
    Finite.of_injective (fun x => x.1) Subtype.val_injective
  exact Nat.card_le_card_of_injective (fiberToAffine hg hQ hR hQR hA hB)
    (fiberToAffine_injective hg hQ hR hQR hA hB)

def exceptionalPrimes (ε : ℕ → ℝ) (q r : ℕ) : Finset ℕ :=
  (reducedKernel q r).primeFactors.filter fun p =>
    overlapScale ε q r / q.gcd r < p

lemma mem_exceptionalPrimes {ε : ℕ → ℝ} {q r p : ℕ} :
    p ∈ exceptionalPrimes ε q r ↔
      p.Prime ∧ p ∣ reducedKernel q r ∧
        overlapScale ε q r / q.gcd r < p ∧ reducedKernel q r ≠ 0 := by
  rw [exceptionalPrimes, Finset.mem_filter, Nat.mem_primeFactors]
  tauto

def exceptionalPrimeProduct (ε : ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∏ p ∈ exceptionalPrimes ε q r, (1 + 1 / p : ℝ)

def largePrimeSum (t : ℝ) (q r : ℕ) : ℝ :=
  ∑ p ∈ (reducedKernel q r).primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)),
    (1 / (p : ℝ))

lemma overlapScale_comm (ε : ℕ → ℝ) (q r : ℕ) :
    overlapScale ε q r = overlapScale ε r q := by
  simp only [overlapScale, max_comm]

lemma reducedKernel_comm (q r : ℕ) : reducedKernel q r = reducedKernel r q := by
  simp only [reducedKernel, Nat.gcd_comm, mul_comm]

lemma exceptionalPrimes_comm (ε : ℕ → ℝ) (q r : ℕ) :
    exceptionalPrimes ε q r = exceptionalPrimes ε r q := by
  simp only [exceptionalPrimes, reducedKernel_comm, overlapScale_comm, Nat.gcd_comm]

lemma exceptionalPrimeProduct_comm (ε : ℕ → ℝ) (q r : ℕ) :
    exceptionalPrimeProduct ε q r = exceptionalPrimeProduct ε r q := by
  simp only [exceptionalPrimeProduct, exceptionalPrimes_comm]

lemma largePrimeSum_comm (t : ℝ) (q r : ℕ) :
    largePrimeSum t q r = largePrimeSum t r q := by
  simp only [largePrimeSum, reducedKernel_comm]

lemma overlapScale_nonneg {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (q r : ℕ) :
    0 ≤ overlapScale ε q r := by
  calc
    0 ≤ (r : ℝ) * ReducedFractions.ψ ε q :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hε q))
    _ ≤ overlapScale ε q r := le_max_left _ _

lemma one_le_exceptionalPrimeProduct (ε : ℕ → ℝ) (q r : ℕ) :
    1 ≤ exceptionalPrimeProduct ε q r := by
  apply Finset.one_le_prod₀
  intro p hp
  have hp_prime : p.Prime := by
    have hp' := (Finset.mem_filter.mp hp).1
    exact Nat.prime_of_mem_primeFactors hp'
  have hp_nonneg : (0 : ℝ) ≤ 1 / p := by positivity
  linarith

lemma largePrimeSum_nonneg (t : ℝ) (q r : ℕ) : 0 ≤ largePrimeSum t q r := by
  apply Finset.sum_nonneg
  intro p hp
  have hp_prime : p.Prime := by
    have hp' := (Finset.mem_filter.mp hp).1
    exact Nat.prime_of_mem_primeFactors hp'
  positivity

lemma diagonal_intersection_real {ε : ℕ → ℝ} (hε : ∀ q, 0 ≤ ε q)
    {q : ℕ} (hq : 0 < q) (hsmall : ReducedFractions.ψ ε q ≤ 1 / 2) :
    volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε q) =
      2 * ReducedFractions.paperWeight ε q := by
  rw [inter_self]
  exact ReducedFractions.volume_paperEvent_real_eq ε hε hq hsmall

lemma sum_diagonal_intersections {ε : ℕ → ℝ} (hε : ∀ q, 0 ≤ ε q)
    (S : Finset ℕ) (hS_pos : ∀ q ∈ S, 0 < q)
    (hsmall : ∀ q ∈ S, ReducedFractions.ψ ε q ≤ 1 / 2) :
    ∑ q ∈ S,
      volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε q) =
      2 * ∑ q ∈ S, ReducedFractions.paperWeight ε q := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  exact diagonal_intersection_real hε (hS_pos q hq) (hsmall q hq)

lemma valMinAbs_natAbs_le_of_intCast_eq {M : ℕ} (hM : 0 < M) (u : ZMod M) (y : ℤ)
    (hy : (y : ZMod M) = u) : u.valMinAbs.natAbs ≤ y.natAbs := by
  letI : NeZero M := ⟨hM.ne'⟩
  have hcast : (u.valMinAbs : ZMod M) = u := ZMod.coe_valMinAbs u
  have hdvd : (M : ℤ) ∣ y - u.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hy, hcast, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hbounds := u.valMinAbs_mem_Ioc
  have hlower := hbounds.1
  have hupper := hbounds.2
  have hMInt : (0 : ℤ) < M := by exact_mod_cast hM
  have hyEq : y = u.valMinAbs + k * M := by linarith
  have habs : |u.valMinAbs| ≤ |y| := by
    by_cases hkNonneg : 0 ≤ k
    · by_cases hkZero : k = 0
      · subst k
        simp [hyEq]
      · have hkOne : (1 : ℤ) ≤ k := by omega
        have hkM : (M : ℤ) ≤ k * M := by
          simpa using mul_le_mul_of_nonneg_right hkOne hMInt.le
        have hyNonneg : 0 ≤ y := by nlinarith
        rw [abs_of_nonneg hyNonneg]
        by_cases huNonneg : 0 ≤ u.valMinAbs
        · rw [abs_of_nonneg huNonneg]
          nlinarith
        · rw [abs_of_neg (lt_of_not_ge huNonneg)]
          nlinarith
    · have hkNeg : k ≤ -1 := by omega
      have hkM : k * (M : ℤ) ≤ -M := by
        simpa using mul_le_mul_of_nonneg_right hkNeg hMInt.le
      have hyNonpos : y ≤ 0 := by nlinarith
      rw [abs_of_nonpos hyNonpos]
      by_cases huNonneg : 0 ≤ u.valMinAbs
      · rw [abs_of_nonneg huNonneg]
        nlinarith
      · rw [abs_of_neg (lt_of_not_ge huNonneg)]
        nlinarith
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at habs
  exact Int.ofNat_le.mp habs

lemma closePairCrossResidue_natAbs_lt {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R)
    {y z : UnitAddCircle}
    (hy : addOrderOf y = g * Q) (hz : addOrderOf z = g * R)
    (hclose : dist y z < ε (g * Q) + ε (g * R)) :
    let a := centerNumerator (g * Q) (Nat.mul_pos hg hQ) y hy
    let b := centerNumerator (g * R) (Nat.mul_pos hg hR) z hz
    let M := g * Q * R
    let u : ZMod M := (a : ZMod M) * R - (b : ZMod M) * Q
    (u.valMinAbs.natAbs : ℝ) < (M : ℝ) * (ε (g * Q) + ε (g * R)) := by
  dsimp only
  let a := centerNumerator (g * Q) (Nat.mul_pos hg hQ) y hy
  let b := centerNumerator (g * R) (Nat.mul_pos hg hR) z hz
  let M := g * Q * R
  let u : ZMod M := (a : ZMod M) * R - (b : ZMod M) * Q
  letI : NeZero M := ⟨mul_ne_zero (mul_ne_zero hg.ne' hQ.ne') hR.ne'⟩
  obtain ⟨j, hj⟩ := closeCenters_crossDifference_near_period
    (ε := ε) (q := g * Q) (r := g * R) (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)
    hy hz hclose
  let w : ℤ := ((a * R : ℕ) : ℤ) - ((b * Q : ℕ) : ℤ) - j * (M : ℕ)
  have hcross :
      ((((a * (g * R) : ℕ) : ℤ) - ((b * (g * Q) : ℕ) : ℤ)) -
          j * ((g * Q) * (g * R) : ℕ)) = (g : ℤ) * w := by
    dsimp only [w, M]
    push_cast
    ring
  rw [hcross] at hj
  have hcast : (w : ZMod M) = u := by
    dsimp only [w, u]
    push_cast
    simp [M]
  have hmin := valMinAbs_natAbs_le_of_intCast_eq (by positivity : 0 < M) u w hcast
  have hgReal : (0 : ℝ) < g := by exact_mod_cast hg
  have hw : (w.natAbs : ℝ) < (M : ℝ) * (ε (g * Q) + ε (g * R)) := by
    rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] at hj
    push_cast at hj
    have hwabs : (w.natAbs : ℝ) = |(w : ℝ)| := by
      rcases w.natAbs_eq with h | h
      · rw [h]
        simp
      · rw [h]
        simp
    have hden : (g : ℝ) * Q * ((g : ℝ) * R) = (g : ℝ) * M := by
      dsimp only [M]
      push_cast
      ring
    rw [hden] at hj
    rw [← hwabs] at hj
    nlinarith
  exact (by exact_mod_cast hmin : (u.valMinAbs.natAbs : ℝ) ≤ w.natAbs).trans_lt hw

lemma isUnit_natAbs_of_isUnit_intCast {K : ℕ} (z : ℤ)
    (h : IsUnit (z : ZMod K)) : IsUnit ((z.natAbs : ℕ) : ZMod K) := by
  rcases z.natAbs_eq with hz | hz
  · have hcast := congrArg (fun x : ℤ => (x : ZMod K)) hz
    have heq : ((z.natAbs : ℕ) : ZMod K) = (z : ZMod K) := by
      simpa using hcast.symm
    exact heq ▸ h
  · have hcast := congrArg (fun x : ℤ => (x : ZMod K)) hz
    have heq : ((z.natAbs : ℕ) : ZMod K) = -(z : ZMod K) := by
      simpa using congrArg Neg.neg hcast.symm
    exact heq ▸ h.neg

lemma closePairCrossResidue_natAbs_coprime {g Q R a b : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (_hR : 0 < R)
    (hQR : Q.Coprime R) (ha : a.Coprime (g * Q)) (hb : b.Coprime (g * R)) :
    let M := g * Q * R
    let u : ZMod M := (a : ZMod M) * R - (b : ZMod M) * Q
    (Q * R).Coprime u.valMinAbs.natAbs := by
  dsimp only
  let M := g * Q * R
  let u : ZMod M := (a : ZMod M) * R - (b : ZMod M) * Q
  let v : ℤ := (a * R : ℕ) - (b * Q : ℕ)
  letI : NeZero M := ⟨mul_ne_zero (mul_ne_zero hg.ne' hQ.ne') _hR.ne'⟩
  letI : NeZero (Q * R) := ⟨mul_ne_zero hQ.ne' _hR.ne'⟩
  have hgcd : (g * Q).gcd (g * R) = g := by
    rw [Nat.gcd_mul_left, hQR.gcd_eq_one, mul_one]
  have hkernel : reducedKernel (g * Q) (g * R) = Q * R := by
    rw [reducedKernel_eq_div_mul_div, hgcd]
    simp [hg.ne']
  have hcop0 := reducedKernel_coprime_normalizedCrossDifference
    (q := g * Q) (r := g * R) (a := a) (b := b) (Nat.mul_pos hg hQ)
    ha.gcd_eq_one hb.gcd_eq_one
  have hnorm : normalizedCrossDifference (g * Q) (g * R) a b = v := by
    rw [normalizedCrossDifference_eq (Nat.mul_pos hg hQ), hgcd]
    simp [hg.ne', v]
  have hcop : (Q * R).Coprime v.natAbs := by simpa [hkernel, hnorm] using hcop0
  have hvUnitNat : IsUnit ((v.natAbs : ℕ) : ZMod (Q * R)) :=
    (ZMod.isUnit_iff_coprime v.natAbs (Q * R)).2 hcop.symm
  have hvUnit : IsUnit (v : ZMod (Q * R)) := by
    rcases v.natAbs_eq with hv | hv
    · have hcast := congrArg (fun x : ℤ => (x : ZMod (Q * R))) hv
      have heq : (v : ZMod (Q * R)) = ((v.natAbs : ℕ) : ZMod (Q * R)) := by
        simpa using hcast
      exact heq ▸ hvUnitNat
    · have hcast := congrArg (fun x : ℤ => (x : ZMod (Q * R))) hv
      have heq : (v : ZMod (Q * R)) = -((v.natAbs : ℕ) : ZMod (Q * R)) := by
        simpa using hcast
      exact heq ▸ hvUnitNat.neg
  have hKM : Q * R ∣ M := by
    dsimp only [M]
    exact ⟨g, by ring⟩
  have hvalEq : (u.valMinAbs : ZMod (Q * R)) = v := by
    have hcoe := ZMod.coe_valMinAbs u
    have hcast := congrArg (ZMod.castHom hKM (ZMod (Q * R))) hcoe
    have hcast' : (u.valMinAbs : ZMod (Q * R)) = ZMod.cast u := by
      simpa only [ZMod.castHom_apply, ZMod.cast_intCast hKM] using hcast
    calc
      (u.valMinAbs : ZMod (Q * R)) = ZMod.cast u := hcast'
      _ = v := by
        dsimp only [u, v]
        rw [ZMod.cast_sub hKM, ZMod.cast_mul hKM, ZMod.cast_mul hKM,
          ZMod.cast_natCast hKM, ZMod.cast_natCast hKM,
          ZMod.cast_natCast hKM, ZMod.cast_natCast hKM]
        push_cast
        rfl
  have hvalUnit : IsUnit (u.valMinAbs : ZMod (Q * R)) := hvalEq ▸ hvUnit
  have hnatUnit : IsUnit ((u.valMinAbs.natAbs : ℕ) : ZMod (Q * R)) :=
    isUnit_natAbs_of_isUnit_intCast u.valMinAbs hvalUnit
  exact (ZMod.isUnit_iff_coprime u.valMinAbs.natAbs (Q * R)).1 hnatUnit |>.symm

lemma closePairCrossResidue_ne_zero {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R)
    {y z : UnitAddCircle} (hy : addOrderOf y = g * Q) (hz : addOrderOf z = g * R)
    (hne : g * Q ≠ g * R) :
    let a := centerNumerator (g * Q) (Nat.mul_pos hg hQ) y hy
    let b := centerNumerator (g * R) (Nat.mul_pos hg hR) z hz
    let M := g * Q * R
    ((a : ZMod M) * R - (b : ZMod M) * Q) ≠ 0 := by
  dsimp only
  let a := centerNumerator (g * Q) (Nat.mul_pos hg hQ) y hy
  let b := centerNumerator (g * R) (Nat.mul_pos hg hR) z hz
  let M := g * Q * R
  letI : NeZero M := ⟨mul_ne_zero (mul_ne_zero hg.ne' hQ.ne') hR.ne'⟩
  intro hu
  have hcast : (a * R : ZMod M) = b * Q := sub_eq_zero.mp hu
  have hmod : a * R ≡ b * Q [MOD M] :=
    (ZMod.natCast_eq_natCast_iff (a * R) (b * Q) M).1 (by simpa using hcast)
  have haR : a * R < M := by
    dsimp only [a, M]
    have ha := centerNumerator_lt (g * Q) (Nat.mul_pos hg hQ) y hy
    nlinarith
  have hbQ : b * Q < M := by
    dsimp only [b, M]
    have hb := centerNumerator_lt (g * R) (Nat.mul_pos hg hR) z hz
    nlinarith
  have hab : a * R = b * Q := hmod.eq_of_lt_of_lt haR hbQ
  have hfrac : (a : ℝ) / (g * Q) = (b : ℝ) / (g * R) := by
    have hgR : (0 : ℝ) < g := by exact_mod_cast hg
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hRR : (0 : ℝ) < R := by exact_mod_cast hR
    field_simp
    have habReal : (a : ℝ) * R = (b : ℝ) * Q := by exact_mod_cast hab
    nlinarith
  have hyz : y = z := by
    rw [center_eq_fraction (g * Q) (Nat.mul_pos hg hQ) y hy,
      center_eq_fraction (g * R) (Nat.mul_pos hg hR) z hz]
    apply congrArg (fun x : ℝ => (x : UnitAddCircle))
    simpa [a, b] using hfrac
  apply hne
  rw [← hy, ← hz, hyz]

noncomputable def closePairNumerators (ε : ℕ → ℝ) (g Q R : ℕ)
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R)
    (x : ↥(closeCenterPairs ε (g * Q) (g * R) (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR))) :
    Fin (g * Q) × Fin (g * R) :=
  let hx := (mem_closeCenterPairs (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR) x.1.1 x.1.2).1 x.2
  (⟨centerNumerator (g * Q) (Nat.mul_pos hg hQ) x.1.1 hx.1,
      centerNumerator_lt (g * Q) (Nat.mul_pos hg hQ) x.1.1 hx.1⟩,
    ⟨centerNumerator (g * R) (Nat.mul_pos hg hR) x.1.2 hx.2.1,
      centerNumerator_lt (g * R) (Nat.mul_pos hg hR) x.1.2 hx.2.1⟩)

noncomputable def closePairCrossResidue (ε : ℕ → ℝ) (g Q R : ℕ)
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R)
    (x : ↥(closeCenterPairs ε (g * Q) (g * R) (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR))) :
    ZMod (g * Q * R) :=
  (closePairNumerators ε g Q R hg hQ hR x).1 * R -
    (closePairNumerators ε g Q R hg hQ hR x).2 * Q

lemma closePairNumerators_injective {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) :
    Function.Injective (closePairNumerators ε g Q R hg hQ hR) := by
  intro x y hxy
  have ha : (closePairNumerators ε g Q R hg hQ hR x).1.1 =
      (closePairNumerators ε g Q R hg hQ hR y).1.1 := by
    exact congrArg (fun z => z.1.1) hxy
  have hb : (closePairNumerators ε g Q R hg hQ hR x).2.1 =
      (closePairNumerators ε g Q R hg hQ hR y).2.1 := by
    exact congrArg (fun z => z.2.1) hxy
  have hx := (mem_closeCenterPairs (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR) x.1.1 x.1.2).1 x.2
  have hy := (mem_closeCenterPairs (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR) y.1.1 y.1.2).1 y.2
  apply Subtype.ext
  apply Prod.ext
  · rw [center_eq_fraction (g * Q) (Nat.mul_pos hg hQ) x.1.1 hx.1,
      center_eq_fraction (g * Q) (Nat.mul_pos hg hQ) y.1.1 hy.1]
    congr 2
    simpa [closePairNumerators] using ha
  · rw [center_eq_fraction (g * R) (Nat.mul_pos hg hR) x.1.2 hx.2.1,
      center_eq_fraction (g * R) (Nat.mul_pos hg hR) y.1.2 hy.2.1]
    congr 2
    simpa [closePairNumerators] using hb

noncomputable def closeResidueFiber (ε : ℕ → ℝ) (g Q R : ℕ)
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (u : ZMod (g * Q * R)) :=
  (closeCenterPairs ε (g * Q) (g * R) (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)).attach.filter
    fun x => closePairCrossResidue ε g Q R hg hQ hR x = u

noncomputable def closeResidueFiberToNumeratorFiber {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (_hQR : Q.Coprime R)
    (u : ZMod (g * Q * R)) (base : ↥(closeResidueFiber ε g Q R hg hQ hR u)) :
    ↥(closeResidueFiber ε g Q R hg hQ hR u) →
      numeratorResidueFiber g Q R
        (closePairNumerators ε g Q R hg hQ hR base.1).1.1
        (closePairNumerators ε g Q R hg hQ hR base.1).2.1 := fun x => by
  let nums := closePairNumerators ε g Q R hg hQ hR x.1
  let baseNums := closePairNumerators ε g Q R hg hQ hR base.1
  refine ⟨nums, ?_⟩
  have hxClose := (mem_closeCenterPairs (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)
    x.1.1.1 x.1.1.2).1 x.1.2
  refine ⟨?_, ?_, ?_⟩
  · exact (centerNumerator_coprime (g * Q) (Nat.mul_pos hg hQ)
      x.1.1.1 hxClose.1)
  · exact (centerNumerator_coprime (g * R) (Nat.mul_pos hg hR)
      x.1.1.2 hxClose.2.1)
  · have hxu := (Finset.mem_filter.mp x.2).2
    have hbaseu := (Finset.mem_filter.mp base.2).2
    have hz : (nums.1.1 * R + baseNums.2.1 * Q : ZMod (g * Q * R)) =
        baseNums.1.1 * R + nums.2.1 * Q := by
      dsimp only [closePairCrossResidue] at hxu hbaseu
      change (nums.1.1 : ZMod (g * Q * R)) * R - nums.2.1 * Q = u at hxu
      change (baseNums.1.1 : ZMod (g * Q * R)) * R - baseNums.2.1 * Q = u at hbaseu
      linear_combination hxu - hbaseu
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using hz)

lemma closeResidueFiberToNumeratorFiber_injective {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hQR : Q.Coprime R)
    (u : ZMod (g * Q * R)) (base : ↥(closeResidueFiber ε g Q R hg hQ hR u)) :
    Function.Injective (closeResidueFiberToNumeratorFiber hg hQ hR hQR u base) := by
  intro x y hxy
  apply Subtype.ext
  exact closePairNumerators_injective hg hQ hR (congrArg Subtype.val hxy)

lemma closeResidueFiber_card_le {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hQR : Q.Coprime R)
    (u : ZMod (g * Q * R)) :
    ((closeResidueFiber ε g Q R hg hQ hR u).card : ℝ) ≤
      ((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g (Q * R) *
        Sieve.gcdPrimeWeight g u.val := by
  letI : NeZero (g * Q * R) :=
    ⟨mul_ne_zero (mul_ne_zero hg.ne' hQ.ne') hR.ne'⟩
  by_cases hempty : closeResidueFiber ε g Q R hg hQ hR u = ∅
  · simp only [hempty, Finset.card_empty, Nat.cast_zero]
    unfold Sieve.gcdPrimeWeight
    positivity
  · have hnonempty : (closeResidueFiber ε g Q R hg hQ hR u).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨baseValue, hbaseValue⟩ := hnonempty
    let base : ↥(closeResidueFiber ε g Q R hg hQ hR u) := ⟨baseValue, hbaseValue⟩
    let A := (closePairNumerators ε g Q R hg hQ hR base.1).1.1
    let B := (closePairNumerators ε g Q R hg hQ hR base.1).2.1
    have hA : A < g * Q := (closePairNumerators ε g Q R hg hQ hR base.1).1.2
    have hB : B < g * R := (closePairNumerators ε g Q R hg hQ hR base.1).2.2
    have hcardNat : (closeResidueFiber ε g Q R hg hQ hR u).card ≤
        Nat.card (numeratorResidueFiber g Q R A B) := by
      letI : Finite (numeratorResidueFiber g Q R A B) :=
        Finite.of_injective (fun x => x.1) Subtype.val_injective
      have hinj := Nat.card_le_card_of_injective
        (closeResidueFiberToNumeratorFiber hg hQ hR hQR u base)
        (closeResidueFiberToNumeratorFiber_injective hg hQ hR hQR u base)
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hinj
    have hnum := numeratorResidueFiber_card_le hg hQ hR hQR hA hB
    have hrelM : (A : ZMod (g * Q * R)) * R - (B : ZMod (g * Q * R)) * Q = u := by
      exact (Finset.mem_filter.mp base.2).2
    have hgM : g ∣ g * Q * R := by
      exact ⟨Q * R, by ring⟩
    have huval : (u.val : ZMod g) = ZMod.cast u := by
      have hval := congrArg (ZMod.castHom hgM (ZMod g)) (ZMod.natCast_zmod_val u)
      simpa only [ZMod.castHom_apply, ZMod.cast_natCast hgM] using hval
    have hrel : (A : ZMod g) * R - (B : ZMod g) * Q = u.val := by
      have hcast := congrArg (ZMod.castHom hgM (ZMod g)) hrelM
      have hcast' : (A : ZMod g) * R - (B : ZMod g) * Q = ZMod.cast u := by
        simpa only [map_sub, map_mul, map_natCast, ZMod.castHom_apply] using hcast
      exact hcast'.trans huval.symm
    have haffine := affineUnitResidues_card_le hg.ne' hQR hrel
    exact (by exact_mod_cast hcardNat.trans hnum :
      ((closeResidueFiber ε g Q R hg hQ hR u).card : ℝ) ≤
        Nat.card (affineUnitResidues g Q R A B)).trans haffine

lemma gcdPrimeWeight_val_eq_natAbs_valMinAbs {g M : ℕ} (hM : 0 < M)
    (hgM : g ∣ M) (u : ZMod M) :
    Sieve.gcdPrimeWeight g u.val = Sieve.gcdPrimeWeight g u.valMinAbs.natAbs := by
  letI : NeZero M := ⟨hM.ne'⟩
  unfold Sieve.gcdPrimeWeight
  apply Finset.prod_congr
  · ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    have hpM : p ∣ M := (Nat.dvd_of_mem_primeFactors hp).trans hgM
    have huval : (u.val : ZMod p) = ZMod.cast u := by
      have hval := congrArg (ZMod.castHom hpM (ZMod p)) (ZMod.natCast_zmod_val u)
      simpa only [ZMod.castHom_apply, ZMod.cast_natCast hpM] using hval
    have hmin : (u.valMinAbs : ZMod p) = ZMod.cast u := by
      have hval := congrArg (ZMod.castHom hpM (ZMod p)) (ZMod.coe_valMinAbs u)
      simpa only [ZMod.castHom_apply, ZMod.cast_intCast hpM] using hval
    constructor
    · intro hpu
      have huZero : (u.val : ZMod p) = 0 := by
        simpa using ((ZMod.natCast_eq_natCast_iff u.val 0 p).2
          (Nat.modEq_zero_iff_dvd.mpr hpu))
      have hcastu : (ZMod.cast u : ZMod p) = 0 := huval.symm.trans huZero
      have hminZero : (u.valMinAbs : ZMod p) = 0 := hmin.trans hcastu
      rcases u.valMinAbs.natAbs_eq with habs | habs
      · have hcast := congrArg (fun z : ℤ => (z : ZMod p)) habs
        have : ((u.valMinAbs.natAbs : ℕ) : ZMod p) = 0 := by
          simpa [hminZero] using hcast.symm
        exact Nat.modEq_zero_iff_dvd.mp
          ((ZMod.natCast_eq_natCast_iff u.valMinAbs.natAbs 0 p).mp (by simpa using this))
      · have hcast := congrArg (fun z : ℤ => (z : ZMod p)) habs
        have : ((u.valMinAbs.natAbs : ℕ) : ZMod p) = 0 := by
          simpa [hminZero] using (congrArg Neg.neg hcast).symm
        exact Nat.modEq_zero_iff_dvd.mp
          ((ZMod.natCast_eq_natCast_iff u.valMinAbs.natAbs 0 p).mp (by simpa using this))
    · intro hpn
      have hnZero : ((u.valMinAbs.natAbs : ℕ) : ZMod p) = 0 :=
        by
          simpa using ((ZMod.natCast_eq_natCast_iff u.valMinAbs.natAbs 0 p).2
            (Nat.modEq_zero_iff_dvd.mpr hpn))
      have hminZero : (u.valMinAbs : ZMod p) = 0 := by
        rcases u.valMinAbs.natAbs_eq with habs | habs
        · have hcast := congrArg (fun z : ℤ => (z : ZMod p)) habs
          have hcast' : (u.valMinAbs : ZMod p) =
              ((u.valMinAbs.natAbs : ℕ) : ZMod p) := by simpa using hcast
          exact hcast'.trans hnZero
        · have hcast := congrArg (fun z : ℤ => (z : ZMod p)) habs
          have hcast' : (u.valMinAbs : ZMod p) =
              -((u.valMinAbs.natAbs : ℕ) : ZMod p) := by simpa using hcast
          simpa [hnZero] using hcast'
      have hcastu : (ZMod.cast u : ZMod p) = 0 := hmin.symm.trans hminZero
      have huZero : (u.val : ZMod p) = 0 := huval.trans hcastu
      exact Nat.modEq_zero_iff_dvd.mp
        ((ZMod.natCast_eq_natCast_iff u.val 0 p).mp (by simpa using huZero))
  · intro p hp
    rfl

def residueMagnitudeFiber (M n : ℕ) [NeZero M] : Finset (ZMod M) :=
  Finset.univ.filter fun u => u.valMinAbs.natAbs = n

lemma residueMagnitudeFiber_card_le_two (M n : ℕ) [NeZero M] :
    (residueMagnitudeFiber M n).card ≤ 2 := by
  classical
  by_cases hempty : residueMagnitudeFiber M n = ∅
  · simp [hempty]
  · obtain ⟨base, hbase⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsubset : residueMagnitudeFiber M n ⊆ {base, -base} := by
      intro u hu
      have huMag : u.valMinAbs.natAbs = n := by
        simpa only [residueMagnitudeFiber, Finset.mem_filter, Finset.mem_univ, true_and] using hu
      have hbaseMag : base.valMinAbs.natAbs = n := by
        simpa only [residueMagnitudeFiber, Finset.mem_filter, Finset.mem_univ, true_and] using hbase
      have hsame : u.valMinAbs.natAbs = base.valMinAbs.natAbs := huMag.trans hbaseMag.symm
      rcases ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp hsame with hubase | hubase
      · simp [hubase]
      · simp [hubase]
    exact (Finset.card_le_card hsubset).trans Finset.card_le_two

def admissibleResidues (M K N : ℕ) [NeZero M] : Finset (ZMod M) :=
  Finset.univ.filter fun u =>
    u.valMinAbs.natAbs ∈ Finset.Ico 1 (1 + N) ∧ K.Coprime u.valMinAbs.natAbs

lemma sum_admissibleResidues_gcdPrimeWeight_le (g M K N : ℕ) [NeZero M] :
    (∑ u ∈ admissibleResidues M K N,
        Sieve.gcdPrimeWeight g u.valMinAbs.natAbs) ≤
      2 * ∑ n ∈ Finset.Ico 1 (1 + N),
        if K.Coprime n then Sieve.gcdPrimeWeight g n else 0 := by
  classical
  have hmaps : ∀ u ∈ admissibleResidues M K N,
      u.valMinAbs.natAbs ∈ Finset.Ico 1 (1 + N) := by
    intro u hu
    have huData : u.valMinAbs.natAbs ∈ Finset.Ico 1 (1 + N) ∧
        K.Coprime u.valMinAbs.natAbs := by
      simpa only [admissibleResidues, Finset.mem_filter, Finset.mem_univ, true_and]
        using hu
    exact huData.1
  calc
    (∑ u ∈ admissibleResidues M K N,
        Sieve.gcdPrimeWeight g u.valMinAbs.natAbs) =
        ∑ n ∈ Finset.Ico 1 (1 + N),
          ∑ u ∈ admissibleResidues M K N with u.valMinAbs.natAbs = n,
            Sieve.gcdPrimeWeight g n := by
      exact (Finset.sum_fiberwise_of_maps_to' hmaps
        (fun n => Sieve.gcdPrimeWeight g n)).symm
    _ ≤ ∑ n ∈ Finset.Ico 1 (1 + N),
        if K.Coprime n then 2 * Sieve.gcdPrimeWeight g n else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hcop : K.Coprime n
      · rw [if_pos hcop, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((admissibleResidues M K N).filter
            fun u => u.valMinAbs.natAbs = n).card ≤ 2 := by
          refine (Finset.card_le_card ?_).trans (residueMagnitudeFiber_card_le_two M n)
          intro u hu
          have huEq := (Finset.mem_filter.mp hu).2
          simpa only [residueMagnitudeFiber, Finset.mem_filter, Finset.mem_univ, true_and]
            using huEq
        have hweight : 0 ≤ Sieve.gcdPrimeWeight g n := by
          unfold Sieve.gcdPrimeWeight
          positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hweight
      · rw [if_neg hcop]
        have hfiber : (admissibleResidues M K N).filter
            (fun u => u.valMinAbs.natAbs = n) = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨u, hu⟩
          have huEq := (Finset.mem_filter.mp hu).2
          have huAdmissible := (Finset.mem_filter.mp hu).1
          have huData : u.valMinAbs.natAbs ∈ Finset.Ico 1 (1 + N) ∧
              K.Coprime u.valMinAbs.natAbs := by
            simpa only [admissibleResidues, Finset.mem_filter, Finset.mem_univ, true_and]
              using huAdmissible
          exact hcop (huEq ▸ huData.2)
        simp [hfiber]
    _ = 2 * ∑ n ∈ Finset.Ico 1 (1 + N),
        if K.Coprime n then Sieve.gcdPrimeWeight g n else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hcop : K.Coprime n <;> simp [hcop]

def overlapMagnitudeCeil (ε : ℕ → ℝ) (q r : ℕ) : ℕ :=
  ⌈2 * overlapScale ε q r / q.gcd r⌉₊

lemma closePairCrossResidue_natAbs_lt_two_overlap_div {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R)
    {y z : UnitAddCircle}
    (hy : addOrderOf y = g * Q) (hz : addOrderOf z = g * R)
    (hclose : dist y z < ε (g * Q) + ε (g * R)) :
    let a := centerNumerator (g * Q) (Nat.mul_pos hg hQ) y hy
    let b := centerNumerator (g * R) (Nat.mul_pos hg hR) z hz
    let M := g * Q * R
    let u : ZMod M := (a : ZMod M) * R - (b : ZMod M) * Q
    (u.valMinAbs.natAbs : ℝ) <
      2 * overlapScale ε (g * Q) (g * R) / g := by
  dsimp only
  let a := centerNumerator (g * Q) (Nat.mul_pos hg hQ) y hy
  let b := centerNumerator (g * R) (Nat.mul_pos hg hR) z hz
  let M := g * Q * R
  let u : ZMod M := (a : ZMod M) * R - (b : ZMod M) * Q
  have hmag := closePairCrossResidue_natAbs_lt hg hQ hR hy hz hclose
  have hgReal : (0 : ℝ) < g := by exact_mod_cast hg
  have hleft := le_max_left
    ((g * R : ℕ) * ReducedFractions.ψ ε (g * Q) : ℝ)
    ((g * Q : ℕ) * ReducedFractions.ψ ε (g * R) : ℝ)
  have hright := le_max_right
    ((g * R : ℕ) * ReducedFractions.ψ ε (g * Q) : ℝ)
    ((g * Q : ℕ) * ReducedFractions.ψ ε (g * R) : ℝ)
  have hscale : (M : ℝ) * (ε (g * Q) + ε (g * R)) ≤
      2 * overlapScale ε (g * Q) (g * R) / g := by
    rw [le_div_iff₀ hgReal]
    simp only [overlapScale, ReducedFractions.ψ]
    simp only [ReducedFractions.ψ] at hleft hright
    dsimp only [M]
    push_cast at hleft hright ⊢
    nlinarith
  exact hmag.trans_le hscale

lemma closePairCrossResidue_mem_admissible {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hQR : Q.Coprime R)
    (hne : g * Q ≠ g * R)
    [NeZero (g * Q * R)]
    (x : ↥(closeCenterPairs ε (g * Q) (g * R)
      (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR))) :
    closePairCrossResidue ε g Q R hg hQ hR x ∈
      admissibleResidues (g * Q * R) (Q * R)
        (overlapMagnitudeCeil ε (g * Q) (g * R)) := by
  let M := g * Q * R
  let u := closePairCrossResidue ε g Q R hg hQ hR x
  let nums := closePairNumerators ε g Q R hg hQ hR x
  have hx := (mem_closeCenterPairs (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)
    x.1.1 x.1.2).1 x.2
  have hune : u ≠ 0 := by
    dsimp only [u, closePairCrossResidue, nums]
    exact closePairCrossResidue_ne_zero hg hQ hR hx.1 hx.2.1 hne
  have hnzero : u.valMinAbs.natAbs ≠ 0 := by
    intro hn
    apply hune
    rw [← ZMod.valMinAbs_eq_zero, ← Int.natAbs_eq_zero]
    exact hn
  have hmag : (u.valMinAbs.natAbs : ℝ) <
      2 * overlapScale ε (g * Q) (g * R) / g := by
    dsimp only [u, closePairCrossResidue, nums]
    exact closePairCrossResidue_natAbs_lt_two_overlap_div hg hQ hR hx.1 hx.2.1 hx.2.2
  have hnle : u.valMinAbs.natAbs ≤ overlapMagnitudeCeil ε (g * Q) (g * R) := by
    have hgcd : (g * Q).gcd (g * R) = g := by
      rw [Nat.gcd_mul_left, hQR.gcd_eq_one, mul_one]
    have hreal : (u.valMinAbs.natAbs : ℝ) ≤
        (overlapMagnitudeCeil ε (g * Q) (g * R) : ℕ) :=
      hmag.le.trans (by simpa only [overlapMagnitudeCeil, hgcd] using
        (Nat.le_ceil (2 * overlapScale ε (g * Q) (g * R) / (g : ℝ))))
    exact_mod_cast hreal
  have hcop : (Q * R).Coprime u.valMinAbs.natAbs := by
    dsimp only [u, closePairCrossResidue, nums]
    exact closePairCrossResidue_natAbs_coprime hg hQ hR hQR
      (by exact centerNumerator_coprime (g * Q) (Nat.mul_pos hg hQ) x.1.1 hx.1)
      (by exact centerNumerator_coprime (g * R) (Nat.mul_pos hg hR) x.1.2 hx.2.1)
  have hrange : u.valMinAbs.natAbs ∈
      Finset.Ico 1 (1 + overlapMagnitudeCeil ε (g * Q) (g * R)) := by
    rw [Finset.mem_Ico]
    omega
  simpa only [admissibleResidues, Finset.mem_filter, Finset.mem_univ, true_and]
    using And.intro hrange hcop

theorem closeCenterPairs_card_le_pollingtonVaughan {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hQR : Q.Coprime R)
    (hne : g * Q ≠ g * R) :
    ((closeCenterPairs ε (g * Q) (g * R)
        (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)).card : ℝ) ≤
      2 * ((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g (Q * R) *
        Sieve.pollingtonVaughanSieveConstant *
        overlapMagnitudeCeil ε (g * Q) (g * R) *
        ((Q * R).totient : ℝ) / (Q * R) *
        Sieve.intervalExceptionalProduct (Q * R)
          (overlapMagnitudeCeil ε (g * Q) (g * R)) := by
  let M := g * Q * R
  let K := Q * R
  let N := overlapMagnitudeCeil ε (g * Q) (g * R)
  let pairs := closeCenterPairs ε (g * Q) (g * R)
    (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)
  letI : NeZero M := ⟨mul_ne_zero (mul_ne_zero hg.ne' hQ.ne') hR.ne'⟩
  have hmaps : ∀ x ∈ pairs.attach,
      closePairCrossResidue ε g Q R hg hQ hR x ∈ admissibleResidues M K N := by
    intro x hx
    exact closePairCrossResidue_mem_admissible hg hQ hR hQR hne x
  have hcardNat : pairs.card = ∑ u ∈ admissibleResidues M K N,
      (closeResidueFiber ε g Q R hg hQ hR u).card := by
    have hfiber := Finset.card_eq_sum_card_fiberwise hmaps
    simpa only [pairs, closeResidueFiber, M, K, N, Finset.card_attach] using hfiber
  have hgM : g ∣ M := ⟨Q * R, by simp only [M]; ring⟩
  have hfactor : 0 ≤ ((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g K := by
    unfold Sieve.gcdPrimeWeight
    positivity
  calc
    (pairs.card : ℝ) = ∑ u ∈ admissibleResidues M K N,
        ((closeResidueFiber ε g Q R hg hQ hR u).card : ℝ) := by
      exact_mod_cast hcardNat
    _ ≤ ∑ u ∈ admissibleResidues M K N,
        (((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g K *
          Sieve.gcdPrimeWeight g u.valMinAbs.natAbs) := by
      apply Finset.sum_le_sum
      intro u hu
      rw [← gcdPrimeWeight_val_eq_natAbs_valMinAbs (by positivity : 0 < M) hgM u]
      exact closeResidueFiber_card_le hg hQ hR hQR u
    _ = (((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g K) *
        ∑ u ∈ admissibleResidues M K N,
          Sieve.gcdPrimeWeight g u.valMinAbs.natAbs := by
      rw [Finset.mul_sum]
    _ ≤ (((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g K) *
        (2 * ∑ n ∈ Finset.Ico 1 (1 + N),
          if K.Coprime n then Sieve.gcdPrimeWeight g n else 0) := by
      exact mul_le_mul_of_nonneg_left (sum_admissibleResidues_gcdPrimeWeight_le g M K N)
        hfactor
    _ ≤ (((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g K) *
        (2 * (Sieve.pollingtonVaughanSieveConstant * N *
          ((K.totient : ℝ) / K) * Sieve.intervalExceptionalProduct K N)) := by
      gcongr
      exact Sieve.weighted_coprime_sum_le_pollingtonVaughan g K N
        (mul_ne_zero hQ.ne' hR.ne')
    _ = 2 * ((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g (Q * R) *
        Sieve.pollingtonVaughanSieveConstant *
        overlapMagnitudeCeil ε (g * Q) (g * R) *
        ((Q * R).totient : ℝ) / (Q * R) *
        Sieve.intervalExceptionalProduct (Q * R)
          (overlapMagnitudeCeil ε (g * Q) (g * R)) := by
      dsimp only [K, N]
      rw [Nat.cast_mul]
      ring

lemma gcdPrimeWeight_eq_gcdPrimeFactorProduct {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Sieve.gcdPrimeWeight a b =
      ∏ p ∈ (a.gcd b).primeFactors, (p : ℝ) / (p - 1 : ℕ) := by
  unfold Sieve.gcdPrimeWeight
  apply Finset.prod_congr
  · rw [Nat.primeFactors_gcd ha hb]
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hpa, hpb⟩
      exact ⟨hpa, Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hpa, hpb, hb⟩⟩
    · rintro ⟨hpa, hpb⟩
      exact ⟨hpa, Nat.dvd_of_mem_primeFactors hpb⟩
  · intro p hp
    rfl

lemma totient_ratio_mul_gcdPrimeWeight {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((a.totient : ℝ) / a) * ((b.totient : ℝ) / b) *
        Sieve.gcdPrimeWeight a b =
      ((a * b).totient : ℝ) / (a * b) := by
  let d := a.gcd b
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hweight : Sieve.gcdPrimeWeight a b =
      ∏ p ∈ d.primeFactors, (p : ℝ) / (p - 1 : ℕ) := by
    exact gcdPrimeWeight_eq_gcdPrimeFactorProduct ha.ne' hb.ne'
  have hratio := Sieve.totient_ratio_mul_primeFactorProduct d hd.ne'
  rw [← hweight] at hratio
  have hweightMul : (d.totient : ℝ) * Sieve.gcdPrimeWeight a b = d := by
    have hdReal : (d : ℝ) ≠ 0 := by positivity
    calc
      (d.totient : ℝ) * Sieve.gcdPrimeWeight a b =
          d * (((d.totient : ℝ) / d) * Sieve.gcdPrimeWeight a b) := by
        field_simp
      _ = d := by rw [hratio, mul_one]
  have htotient : (d.totient : ℝ) * (a * b).totient =
      (a.totient : ℝ) * b.totient * d := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul a b
  have hdtotient : (0 : ℝ) < d.totient := by
    exact_mod_cast (Nat.totient_pos.mpr hd)
  have hcore : (a.totient : ℝ) * b.totient * Sieve.gcdPrimeWeight a b =
      (a * b).totient := by
    apply (mul_left_cancel₀ hdtotient.ne')
    calc
      (d.totient : ℝ) *
          ((a.totient : ℝ) * b.totient * Sieve.gcdPrimeWeight a b) =
          ((a.totient : ℝ) * b.totient) *
            ((d.totient : ℝ) * Sieve.gcdPrimeWeight a b) := by ring
      _ = ((a.totient : ℝ) * b.totient) * d := by rw [hweightMul]
      _ = (d.totient : ℝ) * (a * b).totient := htotient.symm
  calc
    ((a.totient : ℝ) / a) * ((b.totient : ℝ) / b) *
        Sieve.gcdPrimeWeight a b =
        ((a.totient : ℝ) * b.totient * Sieve.gcdPrimeWeight a b) / (a * b) := by
      field_simp
    _ = ((a * b).totient : ℝ) / (a * b) := by rw [hcore]

lemma totient_product_coprime_kernel {g Q R : ℕ}
    (hg : 0 < g) (hQR : Q.Coprime R) :
    g.totient * (g * (Q * R)).totient = (g * Q).totient * (g * R).totient := by
  have hgcdQR : (g * Q).gcd (g * R) = g := by
    rw [Nat.gcd_mul_left, hQR.gcd_eq_one, mul_one]
  have hgcdGK : g.gcd (g * (Q * R)) = g := by
    exact Nat.gcd_eq_left_iff_dvd.mpr (dvd_mul_right g (Q * R))
  have hfirst := Nat.totient_gcd_mul_totient_mul (g * Q) (g * R)
  have hsecond := Nat.totient_gcd_mul_totient_mul g (g * (Q * R))
  rw [hgcdQR] at hfirst
  rw [hgcdGK] at hsecond
  have harg : (g * Q) * (g * R) = g * (g * (Q * R)) := by ring
  rw [harg] at hfirst
  have hmul : ((g * Q).totient * (g * R).totient) * g =
      (g.totient * (g * (Q * R)).totient) * g := by
    calc
      ((g * Q).totient * (g * R).totient) * g =
          g.totient * (g * (g * (Q * R))).totient := hfirst.symm
      _ = (g.totient * (g * (Q * R)).totient) * g := hsecond
  exact (Nat.mul_right_cancel hg hmul).symm

lemma pollingtonVaughan_eulerFactorCancellation {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hQR : Q.Coprime R) :
    ((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g (Q * R) *
        (((Q * R).totient : ℝ) / (Q * R)) =
      ((g * Q).totient : ℝ) * (g * R).totient * g /
        ((g * Q) * (g * R)) := by
  have hratio := totient_ratio_mul_gcdPrimeWeight hg (Nat.mul_pos hQ hR)
  have hratio' : ((g.totient : ℝ) / g) *
      (((Q * R).totient : ℝ) / ((Q : ℝ) * R)) * Sieve.gcdPrimeWeight g (Q * R) =
        ((g * (Q * R)).totient : ℝ) / ((g : ℝ) * (Q * R)) := by
    simpa only [Nat.cast_mul] using hratio
  have htotient : (g.totient : ℝ) * (g * (Q * R)).totient =
      ((g * Q).totient : ℝ) * (g * R).totient := by
    exact_mod_cast totient_product_coprime_kernel hg hQR
  calc
    ((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g (Q * R) *
        (((Q * R).totient : ℝ) / (Q * R)) =
        (g.totient : ℝ) *
          (((g.totient : ℝ) / g) * (((Q * R).totient : ℝ) / (Q * R)) *
            Sieve.gcdPrimeWeight g (Q * R)) := by ring
    _ = (g.totient : ℝ) * (((g * (Q * R)).totient : ℝ) / (g * (Q * R))) := by
      simpa only [Nat.cast_mul] using congrArg (fun x => (g.totient : ℝ) * x) hratio'
    _ = ((g * Q).totient : ℝ) * (g * R).totient / (g * (Q * R)) := by
      rw [← htotient]
      ring
    _ = ((g * Q).totient : ℝ) * (g * R).totient * g /
        ((g * Q) * (g * R)) := by
      field_simp

lemma overlapMagnitudeCeil_le_three_mul {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQR : Q.Coprime R)
    (hthreshold : (g : ℝ) ≤ overlapScale ε (g * Q) (g * R)) :
    (overlapMagnitudeCeil ε (g * Q) (g * R) : ℝ) ≤
      3 * overlapScale ε (g * Q) (g * R) / g := by
  have hgcd : (g * Q).gcd (g * R) = g := by
    rw [Nat.gcd_mul_left, hQR.gcd_eq_one, mul_one]
  have hgReal : (0 : ℝ) < g := by exact_mod_cast hg
  have hratio : 1 ≤ overlapScale ε (g * Q) (g * R) / g := by
    rw [le_div_iff₀ hgReal]
    simpa only [one_mul] using hthreshold
  let D := overlapScale ε (g * Q) (g * R) / g
  have hD : 1 ≤ D := hratio
  have hnonneg : 0 ≤ 2 * D := by positivity
  have hceil := Nat.ceil_lt_add_one hnonneg
  have hceilEq : overlapMagnitudeCeil ε (g * Q) (g * R) = ⌈2 * D⌉₊ := by
    rw [overlapMagnitudeCeil, hgcd]
    congr 1
    dsimp only [D]
    ring
  rw [hceilEq]
  have hthree : 3 * overlapScale ε (g * Q) (g * R) / g = 3 * D := by
    dsimp only [D]
    ring
  rw [hthree]
  linarith

lemma intervalExceptionalProduct_le_exceptionalPrimeProduct {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQR : Q.Coprime R)
    (hε : ∀ n, 0 ≤ ε n) :
    Sieve.intervalExceptionalProduct (Q * R)
        (overlapMagnitudeCeil ε (g * Q) (g * R)) ≤
      exceptionalPrimeProduct ε (g * Q) (g * R) := by
  have hgcd : (g * Q).gcd (g * R) = g := by
    rw [Nat.gcd_mul_left, hQR.gcd_eq_one, mul_one]
  have hkernel : reducedKernel (g * Q) (g * R) = Q * R := by
    rw [reducedKernel_eq_div_mul_div, hgcd]
    simp [hg.ne']
  have hgReal : (0 : ℝ) < g := by exact_mod_cast hg
  have hscale : 0 ≤ overlapScale ε (g * Q) (g * R) := overlapScale_nonneg hε _ _
  have hsubset : (Q * R).primeFactors.filter
      (fun p => overlapMagnitudeCeil ε (g * Q) (g * R) < p) ⊆
      (reducedKernel (g * Q) (g * R)).primeFactors.filter
        (fun p => overlapScale ε (g * Q) (g * R) /
          (g * Q).gcd (g * R) < p) := by
    intro p hp
    have hpData := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simpa only [hkernel] using hpData.1
    · have hceil : 2 * overlapScale ε (g * Q) (g * R) / g ≤
          (overlapMagnitudeCeil ε (g * Q) (g * R) : ℕ) := by
        rw [overlapMagnitudeCeil, hgcd]
        exact Nat.le_ceil _
      have hpReal : (overlapMagnitudeCeil ε (g * Q) (g * R) : ℝ) < p := by
        exact_mod_cast hpData.2
      rw [hgcd]
      have hratioNonneg : 0 ≤ overlapScale ε (g * Q) (g * R) / g := by positivity
      have hratioLe : overlapScale ε (g * Q) (g * R) / g ≤
          2 * overlapScale ε (g * Q) (g * R) / g := by
        calc
          overlapScale ε (g * Q) (g * R) / g ≤
              overlapScale ε (g * Q) (g * R) / g +
                overlapScale ε (g * Q) (g * R) / g :=
            le_add_of_nonneg_right hratioNonneg
          _ = 2 * overlapScale ε (g * Q) (g * R) / g := by ring
      exact hratioLe.trans_lt (hceil.trans_lt hpReal)
  unfold Sieve.intervalExceptionalProduct exceptionalPrimeProduct exceptionalPrimes
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hsubset
  · intro p hp
    positivity
  · intro p hp hpnmem
    have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
    exact le_add_of_nonneg_right (one_div_nonneg.mpr hpPos.le)

theorem closeCenterPairs_card_le_exceptionalPrimeProduct {ε : ℕ → ℝ} {g Q R : ℕ}
    (hε : ∀ n, 0 ≤ ε n)
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hQR : Q.Coprime R)
    (hne : g * Q ≠ g * R)
    (hthreshold : (g : ℝ) ≤ overlapScale ε (g * Q) (g * R)) :
    ((closeCenterPairs ε (g * Q) (g * R)
        (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)).card : ℝ) ≤
      6 * Sieve.pollingtonVaughanSieveConstant *
        (((g * Q).totient : ℝ) * (g * R).totient * g /
          ((g * Q) * (g * R))) *
        (overlapScale ε (g * Q) (g * R) / g) *
        exceptionalPrimeProduct ε (g * Q) (g * R) := by
  have hraw := closeCenterPairs_card_le_pollingtonVaughan (ε := ε) hg hQ hR hQR hne
  have hceil := overlapMagnitudeCeil_le_three_mul (ε := ε) hg hQR hthreshold
  have hexceptional := intervalExceptionalProduct_le_exceptionalPrimeProduct
    (ε := ε) hg hQR hε
  have hcancel := pollingtonVaughan_eulerFactorCancellation hg hQ hR hQR
  have hconstant : 0 ≤ Sieve.pollingtonVaughanSieveConstant :=
    Sieve.pollingtonVaughanSieveConstant_nonneg
  have hcancelNonneg : 0 ≤ ((g * Q).totient : ℝ) * (g * R).totient * g /
      ((g * Q) * (g * R)) := by positivity
  have hintervalNonneg : 0 ≤ Sieve.intervalExceptionalProduct (Q * R)
      (overlapMagnitudeCeil ε (g * Q) (g * R)) := by
    unfold Sieve.intervalExceptionalProduct
    positivity
  have hratioNonneg : 0 ≤ overlapScale ε (g * Q) (g * R) / g := by
    have hgNonneg : (0 : ℝ) ≤ g := by positivity
    exact div_nonneg (hgNonneg.trans hthreshold) hgNonneg
  calc
    ((closeCenterPairs ε (g * Q) (g * R)
        (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)).card : ℝ) ≤
        2 * ((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g (Q * R) *
          Sieve.pollingtonVaughanSieveConstant *
          overlapMagnitudeCeil ε (g * Q) (g * R) *
          ((Q * R).totient : ℝ) / (Q * R) *
          Sieve.intervalExceptionalProduct (Q * R)
            (overlapMagnitudeCeil ε (g * Q) (g * R)) := hraw
    _ = 2 * Sieve.pollingtonVaughanSieveConstant *
        (((g * Q).totient : ℝ) * (g * R).totient * g /
          ((g * Q) * (g * R))) *
        overlapMagnitudeCeil ε (g * Q) (g * R) *
        Sieve.intervalExceptionalProduct (Q * R)
          (overlapMagnitudeCeil ε (g * Q) (g * R)) := by
      rw [← hcancel]
      ring
    _ ≤ 2 * Sieve.pollingtonVaughanSieveConstant *
        (((g * Q).totient : ℝ) * (g * R).totient * g /
          ((g * Q) * (g * R))) *
        (3 * overlapScale ε (g * Q) (g * R) / g) *
        exceptionalPrimeProduct ε (g * Q) (g * R) := by
      let A := 2 * Sieve.pollingtonVaughanSieveConstant *
        (((g * Q).totient : ℝ) * (g * R).totient * g /
          ((g * Q) * (g * R)))
      have hA : 0 ≤ A := by
        dsimp only [A]
        exact mul_nonneg (mul_nonneg (by norm_num) hconstant) hcancelNonneg
      have hthreeNonneg : 0 ≤ 3 * overlapScale ε (g * Q) (g * R) / g := by
        calc
          0 ≤ 3 * (overlapScale ε (g * Q) (g * R) / g) :=
            mul_nonneg (by norm_num) hratioNonneg
          _ = 3 * overlapScale ε (g * Q) (g * R) / g := by ring
      change A * (overlapMagnitudeCeil ε (g * Q) (g * R) : ℝ) *
          Sieve.intervalExceptionalProduct (Q * R)
            (overlapMagnitudeCeil ε (g * Q) (g * R)) ≤
        A * (3 * overlapScale ε (g * Q) (g * R) / g) *
          exceptionalPrimeProduct ε (g * Q) (g * R)
      calc
        A * (overlapMagnitudeCeil ε (g * Q) (g * R) : ℝ) *
            Sieve.intervalExceptionalProduct (Q * R)
              (overlapMagnitudeCeil ε (g * Q) (g * R)) ≤
            A * (3 * overlapScale ε (g * Q) (g * R) / g) *
              Sieve.intervalExceptionalProduct (Q * R)
                (overlapMagnitudeCeil ε (g * Q) (g * R)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil hA)
            hintervalNonneg
        _ ≤ A * (3 * overlapScale ε (g * Q) (g * R) / g) *
            exceptionalPrimeProduct ε (g * Q) (g * R) :=
          mul_le_mul_of_nonneg_left hexceptional (mul_nonneg hA hthreeNonneg)
    _ = 6 * Sieve.pollingtonVaughanSieveConstant *
        (((g * Q).totient : ℝ) * (g * R).totient * g /
          ((g * Q) * (g * R))) *
        (overlapScale ε (g * Q) (g * R) / g) *
        exceptionalPrimeProduct ε (g * Q) (g * R) := by ring

lemma volume_paperEvent_inter_le_closeCenterPairs_mul {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r) ≤
      (closeCenterPairs ε q r hq hr).card * (2 * ε q) := by
  have hENN : volume (ReducedFractions.paperEvent ε q ∩
      ReducedFractions.paperEvent ε r) ≤
      (closeCenterPairs ε q r hq hr).card * ENNReal.ofReal (min 1 (2 * ε q)) := by
    rw [ReducedFractions.paperEvent_eq_approximationEvent,
      ReducedFractions.paperEvent_eq_approximationEvent,
      Helpers.approximationEvent, Helpers.approximationEvent, if_pos hq, if_pos hr]
    exact volume_intersection_le_card_closeCenterPairs ε hq hr
  have hmin : 0 ≤ min 1 (2 * ε q) :=
    le_min (by norm_num) (mul_nonneg (by norm_num) (hε q))
  have hreal := (ENNReal.toReal_le_toReal
    (MeasureTheory.measure_ne_top volume _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top)).2 hENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hmin] at hreal
  rw [measureReal_def]
  exact hreal.trans (mul_le_mul_of_nonneg_left (min_le_right 1 (2 * ε q)) (by positivity))

lemma overlapScale_eq_right_of_le {ε : ℕ → ℝ} {q r : ℕ} (hqr : ε q ≤ ε r) :
    overlapScale ε q r = (q : ℝ) * r * ε r := by
  rw [overlapScale, max_eq_right]
  · simp only [ReducedFractions.ψ]
    ring
  · simp only [ReducedFractions.ψ]
    have hmul := mul_le_mul_of_nonneg_left hqr (show 0 ≤ (q : ℝ) * r by positivity)
    nlinarith

theorem volume_paperEvent_inter_le_pollingtonVaughan_of_le {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hQR : Q.Coprime R)
    (hne : g * Q ≠ g * R)
    (hthreshold : (g : ℝ) ≤ overlapScale ε (g * Q) (g * R))
    (hεle : ε (g * Q) ≤ ε (g * R)) :
    volume.real (ReducedFractions.paperEvent ε (g * Q) ∩
      ReducedFractions.paperEvent ε (g * R)) ≤
      12 * Sieve.pollingtonVaughanSieveConstant *
        ReducedFractions.paperWeight ε (g * Q) *
        ReducedFractions.paperWeight ε (g * R) *
        exceptionalPrimeProduct ε (g * Q) (g * R) := by
  have hvolume := volume_paperEvent_inter_le_closeCenterPairs_mul hε
    (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)
  have hcount := closeCenterPairs_card_le_exceptionalPrimeProduct hε
    hg hQ hR hQR hne hthreshold
  have hscale := overlapScale_eq_right_of_le hεle
  calc
    volume.real (ReducedFractions.paperEvent ε (g * Q) ∩
        ReducedFractions.paperEvent ε (g * R)) ≤
        (closeCenterPairs ε (g * Q) (g * R)
          (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)).card *
            (2 * ε (g * Q)) := hvolume
    _ ≤ (6 * Sieve.pollingtonVaughanSieveConstant *
          (((g * Q).totient : ℝ) * (g * R).totient * g /
            ((g * Q) * (g * R))) *
          (overlapScale ε (g * Q) (g * R) / g) *
          exceptionalPrimeProduct ε (g * Q) (g * R)) *
        (2 * ε (g * Q)) := by
      exact mul_le_mul_of_nonneg_right hcount (mul_nonneg (by norm_num) (hε _))
    _ = 12 * Sieve.pollingtonVaughanSieveConstant *
        ReducedFractions.paperWeight ε (g * Q) *
        ReducedFractions.paperWeight ε (g * R) *
        exceptionalPrimeProduct ε (g * Q) (g * R) := by
      rw [hscale]
      unfold ReducedFractions.paperWeight
      simp only [Nat.cast_mul]
      field_simp
      ring

theorem volume_paperEvent_inter_le_pollingtonVaughan_ordered {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    (hthreshold : (q.gcd r : ℝ) ≤ overlapScale ε q r)
    (hεle : ε q ≤ ε r) :
    volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r) ≤
      12 * Sieve.pollingtonVaughanSieveConstant *
        ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
        exceptionalPrimeProduct ε q r := by
  let g := q.gcd r
  let Q := q / g
  let R := r / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r hq
  have hgq : g ∣ q := Nat.gcd_dvd_left q r
  have hgr : g ∣ r := Nat.gcd_dvd_right q r
  have hgqle : g ≤ q := Nat.le_of_dvd hq hgq
  have hgrle : g ≤ r := Nat.le_of_dvd hr hgr
  have hQ : 0 < Q := Nat.div_pos hgqle hg
  have hR : 0 < R := Nat.div_pos hgrle hg
  have hqeq : g * Q = q := Nat.mul_div_cancel' hgq
  have hreq : g * R = r := Nat.mul_div_cancel' hgr
  have hQR : Q.Coprime R := by
    exact Nat.coprime_div_gcd_div_gcd hg
  have hne' : g * Q ≠ g * R := by simpa only [hqeq, hreq] using hne
  have hthreshold' : (g : ℝ) ≤ overlapScale ε (g * Q) (g * R) := by
    simpa only [g, hqeq, hreq] using hthreshold
  have hεle' : ε (g * Q) ≤ ε (g * R) := by simpa only [hqeq, hreq] using hεle
  have hbound := volume_paperEvent_inter_le_pollingtonVaughan_of_le hε
    hg hQ hR hQR hne' hthreshold' hεle'
  simpa only [hqeq, hreq] using hbound

theorem volume_paperEvent_inter_le_pollingtonVaughan {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    (hthreshold : (q.gcd r : ℝ) ≤ overlapScale ε q r) :
    volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r) ≤
      12 * Sieve.pollingtonVaughanSieveConstant *
        ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
        exceptionalPrimeProduct ε q r := by
  by_cases hεle : ε q ≤ ε r
  · exact volume_paperEvent_inter_le_pollingtonVaughan_ordered hε hq hr hne
      hthreshold hεle
  · have hthreshold' : (r.gcd q : ℝ) ≤ overlapScale ε r q := by
      simpa only [Nat.gcd_comm, overlapScale_comm] using hthreshold
    have hbound := volume_paperEvent_inter_le_pollingtonVaughan_ordered hε hr hq hne.symm
      hthreshold' (le_of_not_ge hεle)
    rw [inter_comm, exceptionalPrimeProduct_comm] at hbound
    convert hbound using 1
    all_goals ring

end

end Submission.Overlap
