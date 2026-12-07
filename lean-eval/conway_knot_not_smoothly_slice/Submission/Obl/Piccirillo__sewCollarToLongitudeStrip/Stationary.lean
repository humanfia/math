import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Panel

namespace Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
noncomputable section

/-- The stationary panel is traversed from its translated rim back to the
knot. This exchanges the two levels of the given embedded sweep. -/
theorem stationary_panel {r k p q : Loop} (D : Site r k p q) :
    Nonempty (Panel D.x D.y D.shared D.other (locus k) (sweep D.v '' cylinder k)) := by
  let B := locus (k.map (· + D.v))
  let translate : Point →ᵃ[ℚ] Point := AffineMap.id ℚ Point + AffineMap.const ℚ Point D.v
  have hB : B = (· + D.v) '' locus k := locus_affine_image k translate
  let A : (Point × ℚ) →ᵃ[ℚ] Point := AffineMap.fst -
    (((LinearMap.id (R := ℚ) (M := ℚ)).smulRight D.v).toAffineMap.comp AffineMap.snd)
  have formula (x : Point) (u : ℚ) : A (x+D.v,u) = sweep D.v (x,1-u) := by
    change x + D.v - u • D.v = x + (1-u) • D.v
    module
  have comp_mem {u : ℚ} (hu : u ∈ unitSeg) : 1-u ∈ unitSeg := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hmap : InjOn A (B ×ˢ unitSeg) := by
    rintro ⟨a,u⟩ ⟨ha,hu⟩ ⟨b,v⟩ ⟨hb,hv⟩ he
    obtain ⟨x,hx,rfl⟩ := hB.subset ha
    obtain ⟨y,hy,rfl⟩ := hB.subset hb
    rw [formula,formula] at he
    have un := D.embedded (x₁ := (x,1-u)) (x₂ := (y,1-v)) ⟨hx,comp_mem hu⟩ ⟨hy,comp_mem hv⟩ he
    obtain ⟨rfl,h⟩ := Prod.mk.inj un
    exact Prod.ext rfl (by linarith)
  have h₀ (x : Point) (_ : x ∈ B) : A (x,0) = x := by
    change x - (0:ℚ) • D.v = x
    simp
  have htotal : A '' (B ×ˢ unitSeg) = sweep D.v '' cylinder k := by
    ext z
    constructor
    · rintro ⟨⟨a,u⟩,⟨ha,hu⟩,rfl⟩
      obtain ⟨x,hx,rfl⟩ := hB.subset ha
      exact ⟨(x,1-u),⟨hx,comp_mem hu⟩,(formula x u).symm⟩
    · rintro ⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩
      exact ⟨(x+D.v,1-u),⟨hB.symm.subset ⟨x,hx,rfl⟩,comp_mem hu⟩,by rw [formula,sub_sub_cancel]⟩
  have htop : A '' (B ×ˢ ({1} : Set ℚ)) = locus k := by
    ext z
    constructor
    · rintro ⟨⟨a,u⟩,⟨ha,hu⟩,rfl⟩
      obtain ⟨x,hx,rfl⟩ := hB.subset ha
      change u = 1 at hu
      subst u
      simpa [formula,sweep] using hx
    · intro hx
      exact ⟨(z+D.v,1),⟨hB.symm.subset ⟨z,hx,rfl⟩,rfl⟩,by simp [formula,sweep]⟩
  have hpoly : Poly B := by
    rw [show B = locus (circuit D.x D.y D.shared D.other) from D.farRim.symm, ← rimClock_image]
    exact (rimClock_pl (Poly.interval 0 4) D.x D.y D.shared D.other (AffineMap.id ℚ ℚ)).image
  have P := panel_of_cylinder D.simpleFar D.farRim (PL.affine _ (hpoly.prod (Poly.interval 0 1)) A) hmap h₀
  rwa [htop,htotal] at P

end
end Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
