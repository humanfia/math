import Submission.Obl.Clifford__collarJetBounds.Collar.Sizes
import Submission.Lib.CliffordMax.Level

/-!
# Absorbing a small multiple of the global bound

All constants can depend on the center and on the derivative order.
-/

open Submission.Lib
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Filter Set Metric
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

open Submission.Lib.CliffordReturn

def Budget (n : ℕ) (V : Profile) (M : ℝ) := ∀ q ∈ unitSection, Size n V q M

def Small (S : Set Profile) (n : ℕ) (F : Profile → Profile) (p : Point) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ q in 𝓝[half] p, ∀ V ∈ S, ∀ M : ℝ,
    Budget n V M → Size n (F V) q (K + M * ε)

def Bounded (S : Set Profile) (n : ℕ) : Prop :=
  ∃ M : ℝ, ∀ V ∈ S, Budget n V M

variable {S : Set Profile} {n : ℕ} {V : Profile} {p : Point} {F G : Profile → Profile}
  {a : Profile} {f : Point → Point}

theorem section_compact : IsCompact unitSection := by
  have he : unitSection = CliffordPolynomial.embed '' CliffordPolynomial.disk := by
    ext q
    constructor
    · rintro ⟨hs,he⟩
      exact ⟨q.1,show dot q.1 q.1 ≤ 1 by linarith, Prod.ext rfl (by
        change 1 - dot q.1 q.1 = q.2
        linarith)⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨sub_nonneg.mpr hy,add_sub_cancel _ _⟩
  rw [he]
  exact CliffordMax.compact_disk.image CliffordJets.cont_embed

theorem section_ne (hp : p ∈ unitSection) : p ≠ 0 := by
  rintro rfl
  simpa [dot_def] using hp.2

theorem budget_one {M : ℝ} (h : Budget n V M) : 1 ≤ M :=
  (h (0,1) ⟨zero_le_one,by simp [dot_def]⟩).1

theorem uniform_size {ι : Type} {P : ι → Point} {A : ι → Profile}
    (h : ∀ j ≤ n, ∃ B : ℝ, ∀ i, ‖iteratedFDeriv ℝ j (A i) (P i)‖ ≤ B) :
    ∃ M : ℝ, ∀ i, Size n (A i) (P i) M := by
  choose b hb using fun j : Fin (n+1) => h j (Nat.le_of_lt_succ j.isLt)
  obtain ⟨M,hm⟩ := (finite_range fun j => b j ^ 2).bddAbove
  refine ⟨max 1 M, fun i => ⟨le_max_left _ _,fun j hj => ?_⟩⟩
  let k : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (hb k i) 2).trans
    ((hm (mem_range_self k)).trans (le_max_right _ _))

theorem size_on_section (hv : Variation V) (n : ℕ) :
    ∃ M : ℝ, Budget n V M := by
  obtain ⟨M,h⟩ := uniform_size (n := n) (P := fun p : unitSection => p.val)
      (A := fun _ => V) (by
    intro j hj
    have hc : ContinuousOn (iteratedFDeriv ℝ j V) unitSection := fun p hp =>
      ((CliffordJacobi.regular_near hv.1 (section_ne hp)).self_of_nhds.continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    obtain ⟨B,hb⟩ := section_compact.exists_bound_of_continuousOn hc
    exact ⟨B, fun p => hb p p.property⟩)
  exact ⟨M, fun p hp => h ⟨p,hp⟩⟩

theorem size_inside {t : ℝ} (h : JetBounds S t) (n : ℕ) :
    ∃ M : ℝ, ∀ V ∈ S, ∀ q ∈ unitSection, t ≤ q.2 → Size n V q M := by
  let I := {z : Profile × Point // z.1 ∈ S ∧ z.2 ∈ unitSection ∧ t ≤ z.2.2}
  obtain ⟨M,hM⟩ := uniform_size (n := n) (P := fun z : I => z.val.2)
    (A := fun z => z.val.1) (by
      intro j _
      obtain ⟨B,hb⟩ := h j
      exact ⟨B,fun z => hb _ z.property.1 _ z.property.2.1 z.property.2.2⟩)
  exact ⟨M,fun V hv q hq hqt => hM ⟨(V,q),hv,hq,hqt⟩⟩

/-- A local representation by a smooth change of variables and a smooth multiplier. -/
structure Pull (S : Set Profile) (G F : Profile → Profile) (a : Profile)
    (f : Point → Point) (p : Point) : Prop where
  smooth : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ a q ∧ ContDiffAt ℝ ∞ f q
  rep : ∀ᶠ q in 𝓝[half] p, f q ∈ half ∧ ∀ V ∈ S, ContDiffAt ℝ ∞ (G V) q ∧
    ContDiffAt ℝ ∞ (F V) (f q) ∧ G V q = a q * F V (f q)

theorem Pull.cost (h : Pull S G F a f p) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q in 𝓝[half] p, ∀ V ∈ S, ∀ M : ℝ,
      Size n (F V) (f q) M → Size n (G V) q (C * M) := by
  obtain ⟨A,B⟩ := h.smooth.self_of_nhds
  obtain ⟨C,hC,hc⟩ := transfer A B n
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,h.smooth.filter_mono nhdsWithin_le_nhds,
    hc.filter_mono nhdsWithin_le_nhds,h.rep,eventually_eventually_nhdsWithin.mpr h.rep] with q hq hs htr hr he
  intro V hv M hm
  obtain ⟨hg,hf,_⟩ := hr.2 V hv
  have hu := htr (F V) hf hs.1 hs.2 M hm
  refine ⟨hu.1,fun j hj => ?_⟩
  have he' : G V =ᶠ[𝓝[half] q] fun z => a z * F V (f z) :=
    he.mono fun _ hz => (hz.2 V hv).2.2
  rw [half_deriv hg (hs.1.mul (hf.comp q hs.2)) hq he']
  exact hu.2 j hj

theorem Small.pull (h : Small S n F (f p)) (d : Pull S G F a f p) :
    Small S n G p := by
  intro ε he
  obtain ⟨C,hC,hc⟩ := d.cost n
  have hcp := zero_lt_one.trans_le hC
  obtain ⟨K,hk⟩ := h (ε / C) (div_pos he hcp)
  have ht : Tendsto f (𝓝[half] p) (𝓝[half] (f p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.smooth.self_of_nhds.2.continuousAt.continuousWithinAt,
      d.rep.mono fun _ hh => hh.1⟩
  refine ⟨C*K,?_⟩
  filter_upwards [hc,ht.eventually hk] with q hq hq'
  intro V hv M hm
  convert hq V hv _ (hq' V hv M hm) using 1
  field_simp

theorem absorb (hs : ∀ V ∈ S, Variation V) (hi : ∀ t : ℝ, 0 < t → JetBounds S t)
    (h : ∀ p ∈ unitSection, p.2 = 0 → Small S n id p) : Bounded S n := by
  let prop (t : Set Point) := ∃ K : ℝ, ∀ p ∈ t, ∀ V ∈ S, ∀ M : ℝ,
    Budget n V M → Size n V p (K + M * (1/2))
  have hb : prop unitSection := by
    apply section_compact.induction_on (p := prop)
    · exact ⟨0, by simp⟩
    · exact fun _ _ hst ⟨K,hK⟩ => ⟨K,fun p hp => hK p (hst hp)⟩
    · rintro s t ⟨K,hK⟩ ⟨L,hL⟩
      refine ⟨max K L, ?_⟩
      rintro p (hp|hp) V hv M hm
      · exact (hK p hp V hv M hm).mono (add_le_add_left (le_max_left _ _) _)
      · exact (hL p hp V hv M hm).mono (add_le_add_left (le_max_right _ _) _)
    intro p hp
    rcases hp.1.eq_or_lt with he | ht
    · obtain ⟨K,hk⟩ := h p hp he.symm (1/2) (by norm_num)
      exact ⟨_,hk.filter_mono (nhdsWithin_mono _ (show unitSection ⊆ half from
        fun _ hu => hu.1)),K,fun _ hg => hg⟩
    · obtain ⟨K,hk⟩ := size_inside (hi (p.2/2) (half_pos ht)) n
      refine ⟨unitSection ∩ {q | p.2/2 < q.2},
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (continuousAt_snd.eventually (lt_mem_nhds (half_lt_self ht)))),K,?_⟩
      exact fun q hq V hv M hm => (hk V hv q hq.1 (le_of_lt hq.2)).mono
        (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (budget_one hm)) (by norm_num)))
  obtain ⟨K,hk⟩ := hb
  refine ⟨2*K,fun V hv => ?_⟩
  obtain ⟨M,hm⟩ := size_on_section (hs V hv) n
  have hfix (u : ℝ) (hu : Budget n V u) : Budget n V (K + u * (1/2)) :=
    fun p hp => hk p hp V hv u hu
  let T := {m : ℝ | Budget n V m}
  have hne : T.Nonempty := ⟨M,hm⟩
  have hbd : BddBelow T := ⟨1,fun _ hu => budget_one hu⟩
  have hmin : Budget n V (sInf T) := by
    intro p hp
    exact ⟨le_csInf hne fun _ hu => (hu p hp).1,
      fun j hj => le_csInf hne fun _ hu => (hu p hp).2 j hj⟩
  have hle' : sInf T ≤ K + sInf T * (1/2) := csInf_le hbd (hfix _ hmin)
  exact fun p hp => (hmin p hp).mono (by linarith only [hle'])

end Submission.Obl.Clifford__collarJetBounds.Collar
