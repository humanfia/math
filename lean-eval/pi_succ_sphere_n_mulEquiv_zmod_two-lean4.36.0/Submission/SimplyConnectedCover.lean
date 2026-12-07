import Mathlib.Topology.Homotopy.Lifting

noncomputable section

namespace Submission.SimplyConnectedCover

open scoped unitInterval

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
variable {p : E → X}

/-- Send a loop in the base of a covering to the endpoint of its lift
starting at a specified point of the total space. -/
def endpointMap (cov : IsCoveringMap p) (e : E) :
    FundamentalGroup X (p e) → p ⁻¹' ({p e} : Set X) :=
  fun γ => cov.monodromy γ.toPath ⟨e, rfl⟩

private theorem monodromy_cast_target_val
    (cov : IsCoveringMap p) {x y y' : X}
    (γ : Path.Homotopic.Quotient x y)
    (e : p ⁻¹' ({x} : Set X)) (hy : y' = y) :
    (cov.monodromy (γ.cast rfl hy) e).1 =
      (cov.monodromy γ e).1 := by
  subst y'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- If the total space is simply connected, every point of the chosen
covering fiber is the endpoint of a lifted loop. -/
theorem surjective_endpointMap [SimplyConnectedSpace E]
    (cov : IsCoveringMap p) (e : E) :
    Function.Surjective (endpointMap cov e) := by
  rintro ⟨e', he'⟩
  change p e' = p e at he'
  let γ : Path e e' :=
    PathConnectedSpace.somePath e e'
  let δ : Path (p e) (p e) :=
    (γ.map cov.continuous).cast rfl he'.symm
  refine
    ⟨FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk δ), ?_⟩
  change
    cov.monodromy (Path.Homotopic.Quotient.mk δ) ⟨e, rfl⟩ =
      ⟨e', he'⟩
  apply Subtype.ext
  dsimp only [δ]
  rw [Path.Homotopic.Quotient.mk_cast]
  exact
    (monodromy_cast_target_val cov
      (Path.Homotopic.Quotient.mk
        (γ.map cov.continuous))
      ⟨e, rfl⟩ he'.symm).trans <|
      by
        exact
          (DFunLike.congr_fun
            ((cov.eq_liftPath_iff' _).mpr
              ⟨rfl, γ.source⟩).symm 1).trans
            γ.target

/-- If the total space is simply connected, two base loops whose lifts
have the same endpoint are homotopic. -/
theorem injective_endpointMap [SimplyConnectedSpace E]
    (cov : IsCoveringMap p) (e : E) :
    Function.Injective (endpointMap cov e) := by
  intro α β hαβ
  obtain ⟨α⟩ := α
  obtain ⟨β⟩ := β
  change
    Path.Homotopic.Quotient (p e) (p e) at α β
  obtain ⟨γ, rfl⟩ :=
    Path.Homotopic.Quotient.mk_surjective α
  obtain ⟨δ, rfl⟩ :=
    Path.Homotopic.Quotient.mk_surjective β
  let e₀ : p ⁻¹' ({p e} : Set X) :=
    ⟨e, rfl⟩
  let u : p ⁻¹' ({p e} : Set X) :=
    cov.monodromy (Path.Homotopic.Quotient.mk γ) e₀
  let v : p ⁻¹' ({p e} : Set X) :=
    cov.monodromy (Path.Homotopic.Quotient.mk δ) e₀
  have huv : u = v := by
    simpa only [endpointMap, e₀, u, v] using hαβ
  let Γ₀ : C(I, E) :=
    cov.liftPath γ e γ.source
  let Δ₀ : C(I, E) :=
    cov.liftPath δ e δ.source
  let Γ : Path e u.1 :=
    ⟨Γ₀, by
      change cov.liftPath γ e γ.source 0 = e
      exact cov.liftPath_zero γ e γ.source,
      by
        change
          cov.liftPath γ e γ.source 1 =
            (cov.monodromy
              (Path.Homotopic.Quotient.mk γ) e₀).1
        rfl⟩
  let Δu : Path e u.1 :=
    (show Path e v.1 from
      ⟨Δ₀, by
        change cov.liftPath δ e δ.source 0 = e
        exact cov.liftPath_zero δ e δ.source,
        by
          change
            cov.liftPath δ e δ.source 1 =
              (cov.monodromy
                (Path.Homotopic.Quotient.mk δ) e₀).1
          rfl⟩).cast rfl (congrArg Subtype.val huv)
  have hpaths :
      Path.Homotopic.Quotient.mk Γ =
        Path.Homotopic.Quotient.mk Δu :=
    Subsingleton.elim _ _
  have hmaps :=
    congrArg
      (fun q =>
        q.map (⟨p, cov.continuous⟩ : C(E, X)))
      hpaths
  have hΓ :
      Γ.map cov.continuous = γ.cast rfl u.2 := by
    ext t
    exact congrFun (cov.liftPath_lifts γ e γ.source) t
  have hΔ :
      Δu.map cov.continuous = δ.cast rfl u.2 := by
    ext t
    exact congrFun (cov.liftPath_lifts δ e δ.source) t
  change
    Path.Homotopic.Quotient.mk
        (Γ.map cov.continuous) =
      Path.Homotopic.Quotient.mk
        (Δu.map cov.continuous) at hmaps
  rw [hΓ, hΔ] at hmaps
  have hmaps' :=
    congrArg
      (fun q :
          Path.Homotopic.Quotient (p e) (p u.1) =>
        q.cast rfl u.2.symm)
      hmaps
  congr 1
  all_goals
    change
      Path.Homotopic.Quotient.mk γ =
        Path.Homotopic.Quotient.mk δ
    first
      | exact hmaps'
      | simpa only [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.cast_cast,
          Path.Homotopic.Quotient.cast_rfl_rfl] using hmaps'

/-- The fundamental group of the base of a simply connected covering is,
as a set, exactly its fiber over a chosen basepoint. -/
def fundamentalGroupEquivFiber [SimplyConnectedSpace E]
    (cov : IsCoveringMap p) (e : E) :
    FundamentalGroup X (p e) ≃ p ⁻¹' ({p e} : Set X) :=
  Equiv.ofBijective (endpointMap cov e)
    ⟨injective_endpointMap cov e, surjective_endpointMap cov e⟩

end Submission.SimplyConnectedCover
