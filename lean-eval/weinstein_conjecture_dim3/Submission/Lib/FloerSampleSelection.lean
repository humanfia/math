-- Adapted from: here:o028
import Submission.Lib.FloerMinmax

/-! # Selection on finite samples with infinitely many geometric labels

Near-minimizing representatives are enough to give the sample comparison.
Each representative can have its own labels and the set of attainable levels
can be infinite. Only the single highest action of each representative is
used when taking the infimum.
-/

noncomputable section
namespace Submission.Lib.FloerSampleSelection

open Set Submission.Lib.FloerMinmax

/-- Choose actual spectral values simultaneously from bounded-below families
of representative levels. A gain is retained for each ordered pair. -/
theorem select_thickened {Q : Type*} {Z : Q → Type*} (level : (q : Q) → Z q → ℝ)
    (represented : ∀ q, Nonempty (Z q)) (K : Q → Set ℝ) (bounds : ∀ q, BddBelow (K q))
    (G : Q → Q → Set ℝ) {δ : ℝ} (pos : 0 < δ)
    (spec : ∀ q z, level q z ∈ Metric.thickening δ (K q))
    (cont : ∀ p q z, ∃ w v, v ∈ G p q ∧ level q w ≤ level p z + v + δ) :
    ∃ a : Q → ℝ, (∀ q, a q ∈ K q) ∧
      ∀ p q, ∃ v ∈ G p q, a q ≤ a p + v + 4 * δ := by
  classical
  let m (q : Q) := sInf (range (level q))
  have hb (q : Q) : BddBelow (range (level q)) := by
    obtain ⟨b,hb⟩ := bounds q
    refine ⟨b - δ, ?_⟩
    rintro y ⟨z,rfl⟩
    obtain ⟨x,hx,h⟩ := Metric.mem_thickening_iff.mp (spec q z)
    rw [Real.dist_eq,abs_lt] at h
    linarith [hb hx]
  have near (q : Q) : ∃ z, level q z < m q + δ := by
    have : Nonempty (Z q) := represented q
    obtain ⟨_, ⟨z,rfl⟩, hz⟩ := exists_lt_of_csInf_lt (range_nonempty (level q))
      (show m q < m q + δ by linarith)
    exact ⟨z,hz⟩
  choose z hz using near
  have cert (q : Q) := Metric.mem_thickening_iff.mp (spec q (z q))
  choose a ha hclose using cert
  refine ⟨a,ha,?_⟩
  intro p q
  obtain ⟨w,v,hv,hw⟩ := cont p q (z p)
  have low : m q ≤ level q w := csInf_le (hb q) (mem_range_self w)
  have hp := hclose p
  have hq := hclose q
  rw [Real.dist_eq,abs_lt] at hp hq
  exact ⟨v,hv,by linarith [hz q]⟩

private def oneValue (a : ℝ) : FilteredClass ℝ where
  action := id
  supports := {{a}}
  represented := singleton_nonempty _
  nonzero := by rintro _ rfl; exact Finset.singleton_nonempty _
  finiteSpectrum := by
    refine (finite_singleton a).subset ?_
    rintro _ ⟨x,⟨s,hs,hx⟩,rfl⟩
    obtain rfl : s = {a} := hs
    exact Finset.mem_singleton.mp hx

/-- Package a finite sample of representatives as the real-labelled classes
in the transport theorem. The endpoint actions of the output are exact. -/
theorem sample_of_representatives {Q : Type*} (F : Finset Q) {Z : F → Type*}
    (level : (q : F) → Z q → ℝ) (represented : ∀ q, Nonempty (Z q))
    (K : Q → Set ℝ) (compact : ∀ q ∈ F, IsCompact (K q)) (G : Q → Q → Set ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (spec : ∀ (q : F) z, level q z ∈ Metric.thickening (τ / 4) (K q))
    (cont : ∀ (p q : F) z, ∃ w v, v ∈ G p q ∧ level q w ≤ level p z + v + τ / 4) :
    ∃ C : Q → FilteredClass ℝ,
      (∀ q ∈ F, ∀ s : (C q).supports, ∀ x ∈ s.val, (C q).action x ∈ K q) ∧
      ∀ p ∈ F, ∀ q ∈ F, ∀ s : (C p).supports, ∃ w : (C q).supports,
        ∀ y ∈ w.val, ∃ x ∈ s.val, ∃ v ∈ G p q, (C q).action y ≤ (C p).action x + v + τ := by
  classical
  obtain ⟨a,ha,hcomp⟩ := select_thickened (δ := τ / 4) level represented (fun q : F => K q)
    (fun q => (compact q q.property).bddBelow) (fun p q : F => G p q) (by positivity) spec cont
  let A (q : Q) := if h : q ∈ F then a ⟨q,h⟩ else 0
  have hA (q : F) : A q = a q := dite_eq_left q.property
  refine ⟨fun q => oneValue (A q), ?_, ?_⟩
  · intro q hq s x hx
    have he : s.val = {A q} := s.property
    obtain rfl := Finset.mem_singleton.mp (he ▸ hx)
    exact (hA ⟨q,hq⟩).symm ▸ ha ⟨q,hq⟩
  · intro p hp q hq s
    refine ⟨⟨{A q},rfl⟩,?_⟩
    intro y hy
    obtain rfl : y = A q := Finset.mem_singleton.mp hy
    have he : s.val = {A p} := s.property
    obtain ⟨v,hv,hb⟩ := hcomp ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨A p,he ▸ Finset.mem_singleton_self _,v,hv,?_⟩
    change A q ≤ A p + v + τ
    rw [show A q = _ from hA ⟨q,hq⟩,show A p = _ from hA ⟨p,hp⟩]
    linarith

private theorem entry_of_support {R ι κ : Type*} [Ring R]
    (L : (ι →₀ R) →ₗ[R] (κ →₀ R)) (v : ι →₀ R) {j : κ} (hj : j ∈ (L v).support) :
    ∃ i ∈ v.support, j ∈ (L (Finsupp.single i 1)).support := by
  classical
  have decomp : L v = v.sum (fun i r => L (Finsupp.single i r)) := by
    conv_lhs => rw [← v.sum_single,map_finsuppSum]
  rw [decomp] at hj
  obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hj)
  have basis : Finsupp.single i (v i) = v i • Finsupp.single i (1 : R) := by
    rw [Finsupp.smul_single',mul_one]
  rw [basis,map_smul] at hj
  exact ⟨i,hi,Finsupp.support_smul hj⟩

/-- Nonzero classes and continuation matrices suffice, even when infinitely
many different action values occur among their representatives. Matrix entries
may use different gains. Each output has a single label with an exact critical
value. -/
theorem sample_of_chain_maps {Q R : Type*} [Ring R] (F : Finset Q) (ι : F → Type*)
    (B : (q : F) → Submodule R (ι q →₀ R)) (z : (q : F) → ι q →₀ R)
    (hz : ∀ q, z q ∉ B q) (act : (q : F) → ι q → ℝ)
    (K : Q → Set ℝ) (compact : ∀ q ∈ F, IsCompact (K q)) (G : Q → Q → Set ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (spec : ∀ q : F, ∀ v : ι q →₀ R, v - z q ∈ B q → ∀ i ∈ v.support,
      act q i ∈ Metric.thickening (τ / 4) (K q))
    (L : (p q : F) → (ι p →₀ R) →ₗ[R] (ι q →₀ R))
    (mapB : ∀ p q, B p ≤ (B q).comap (L p q))
    (mapz : ∀ p q, L p q (z p) - z q ∈ B q)
    (entries : ∀ (p q : F) i j, j ∈ (L p q (Finsupp.single i 1)).support →
      ∃ g ∈ G p q, act q j ≤ act p i + g + τ / 4) :
    ∃ C : Q → FilteredClass ℝ,
      (∀ q ∈ F, ∀ s : (C q).supports, ∀ x ∈ s.val, (C q).action x ∈ K q) ∧
      ∀ p ∈ F, ∀ q ∈ F, ∀ s : (C p).supports, ∃ w : (C q).supports,
        ∀ y ∈ w.val, ∃ x ∈ s.val, ∃ g ∈ G p q, (C q).action y ≤ (C p).action x + g + τ := by
  classical
  let Rep (q : F) := {v : ι q →₀ R // v - z q ∈ B q}
  have nonempty (q : F) : Nonempty (Rep q) := ⟨z q, by simp⟩
  have nonzero (q : F) (v : Rep q) : v.val.support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro h0
    exact hz q (by simpa [h0] using v.property)
  let level (q : F) (v : Rep q) := v.val.support.sup' (nonzero q v) (act q)
  have active (q : F) (v : Rep q) : ∃ i ∈ v.val.support, level q v = act q i :=
    Finset.exists_mem_eq_sup' (nonzero q v) (act q)
  apply sample_of_representatives F level nonempty K compact G hτ
  · intro q v
    obtain ⟨i,hi,he⟩ := active q v
    exact he ▸ spec q v.val v.property i hi
  · intro p q v
    have hclass : L p q v.val - z q ∈ B q := by
      have h : L p q (v.val - z p) ∈ B q := mapB p q v.property
      rw [map_sub] at h
      simpa only [sub_add_sub_cancel] using (B q).add_mem h (mapz p q)
    let w : Rep q := ⟨L p q v.val,hclass⟩
    obtain ⟨j,hj,he⟩ := active q w
    obtain ⟨i,hi,hij⟩ := entry_of_support (L p q) v.val hj
    obtain ⟨g,hg,he'⟩ := entries p q i j hij
    have hbound : act p i ≤ level p v := Finset.le_sup' (act p) hi
    exact ⟨w,g,hg,by linarith⟩

end Submission.Lib.FloerSampleSelection
