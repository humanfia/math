-- Adapted from this LOT tree, o064/x0160 at 021555a, LocalPairChart.lean.
-- Adapted from this LOT tree, o060/x0158 at 4d37e99, LocalPairChart.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.RankTransport
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.BorelLocalSets

/-! # Excision and local critical groups in equivariant charts -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.LocalPairChart

open Submission.Obl.Weinstein__stoppedBorelMorseFiltration

open Set Topology CellHomology MorseFiltration BorelNeighborhood
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev Patch (O U : Set X) := {v : O | v.val ∈ U}
private abbrev missing (O U K : Set X) : Set (Patch O U) := {x | x.val.val ∉ K}

private def inclusion (O U : Set X) : C(Patch O U,U) :=
  ⟨fun v => ⟨v.val.val,v.property⟩,(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private theorem inclusion_open {O U : Set X} (ho : IsOpen O) : IsOpenEmbedding (inclusion O U) := by
  let e : Patch O U ≃ₜ {v : U | v.val ∈ O} := {
    toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
    invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  exact (ho.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

private theorem localize (U K O : Set X) (closed : IsClosed K) (ho : IsOpen O) (subset : K ⊆ O) (n : ℕ) :
    (ExactPair U (U \ K) (n+1) ↔ ExactMod (missing O U K) n) ∧
    (RankPair U (U \ K) (n+1) ↔ RankMod (missing O U K) n) := by
  let A : Set U := {x | x.val ∉ K}
  have eq : (Subtype.val : U → X) ⁻¹' (U \ K) = A := by ext x; simp [A]
  have oa : IsOpen A := closed.isOpen_compl.preimage continuous_subtype_val
  have cover (x : U) : x ∈ range (inclusion O U) ∨ x ∈ A := by
    by_cases h : x.val ∈ K
    · exact Or.inl ⟨⟨⟨x.val,subset h⟩,x.property⟩,rfl⟩
    · exact Or.inr h
  rw [exactPair_iff,rank_subtype,eq]
  exact ⟨exactMod_excision (inclusion O U) (inclusion_open ho) oa Subset.rfl cover n,
    rank_excision (inclusion O U) (inclusion_open ho) oa Subset.rfl cover n⟩

/-- Local relative vanishing and rank depend only on an open chart around
the closed part removed from the upper sublevel. -/
theorem pairs_transfer (U K O : Set X) (V L P : Set Y)
    (hk : IsClosed K) (hl : IsClosed L) (ho : IsOpen O) (hp : IsOpen P) (hko : K ⊆ O) (hlp : L ⊆ P)
    (e : O ≃ₜ P) (upper : ∀ x : O, x.val ∈ U ↔ (e x).val ∈ V)
    (puncture : ∀ x : O, x.val ∈ U \ K ↔ (e x).val ∈ V \ L) (n : ℕ) :
    (ExactPair U (U \ K) (n+1) ↔ ExactPair V (V \ L) (n+1)) ∧
    (RankPair U (U \ K) (n+1) ↔ RankPair V (V \ L) (n+1)) := by
  obtain ⟨hx,rx⟩ := localize U K O hk ho hko n
  obtain ⟨hy,ry⟩ := localize V L P hl hp hlp n
  let d : Patch O U ≃ₜ Patch P V := e.subtype upper
  have p : d ⁻¹' missing P V L = missing O U K := by
    ext x
    have h := puncture x.val
    have h' := (upper x.val).mp x.property
    change (e x.val).val ∉ L ↔ x.val.val ∉ K
    exact ⟨fun hn => (h.mpr ⟨h',hn⟩).2,fun hn => (h.mp ⟨x.property,hn⟩).2⟩
  have back : d.symm ⁻¹' missing O U K = missing P V L := by rw [← p]; ext y; simp
  exact ⟨hx.trans ((exactMod_homeomorph d p n).trans hy.symm),
    rx.trans ((Iff.intro (rank_homeomorph d.symm back) (rank_homeomorph d p)).trans ry.symm)⟩

private theorem orbit_inside {b c N : ℕ} (B : Presentation b c N X) {S : Set (State b c)}
    (stable : ∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) S S) (x : S) : B.liftSet (orbit x.val) ⊆ B.liftSet S := by
  apply Set.image_mono
  apply Set.prod_mono_left
  rintro _ ⟨z,hz,rfl⟩
  exact stable z hz x.property

/-- Corresponding marked orbits have the same finite Borel local groups
in positive degrees when their critical sublevels agree in invariant charts. -/
theorem critical_groups {b c b' c' N : ℕ} (B : Presentation b c N X) (C : Presentation b' c' N Y)
    {S : Set (State b c)} {T : Set (State b' c')} (so : IsOpen S) (to' : IsOpen T)
    (hS : ∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) S S)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) T T)
    (e : S ≃ₜ T) (equiv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x y : S, y.val = rotate z x.val →
      (e y).val = rotate z (e x).val)
    (f : State b c → ℝ) (g : State b' c' → ℝ)
    (invf : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x)
    (invg : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, g (rotate z x) = g x) (x : S)
    (level : ∀ v : S, f v.val ≤ f x.val ↔ g (e v).val ≤ g (e x).val) (n : ℕ) :
    (B.localExact f x.val (n+1) ↔ C.localExact g (e x).val (n+1)) ∧
    (B.localRankAtMostOne f x.val (n+1) ↔ C.localRankAtMostOne g (e x).val (n+1)) := by
  obtain ⟨H,hu,hp⟩ := critical_chart B C hS hT e equiv f g invf invg x level
  let : T2Space X := AutonomousFiber.hausdorff B
  let : T2Space Y := AutonomousFiber.hausdorff C
  exact pairs_transfer _ _ _ _ _ _ (AutonomousFiber.lift_compact B (AutonomousFiber.orbit_compact x.val)).isClosed
    (AutonomousFiber.lift_compact C (AutonomousFiber.orbit_compact (e x).val)).isClosed (lift_open B so) (lift_open C to')
    (orbit_inside B hS x) (orbit_inside C hT (e x)) H hu hp n

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.LocalPairChart
