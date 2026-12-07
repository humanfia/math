import Submission.Obl.br3_rw_degree_controlled_collision_localization.Interfaces

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

/-- The finite list of power reserves used in the local construction. -/
structure ZoomBounds (ρ η h s ε : ℝ) : Prop where
  collision : h ^ (s + 2 * ε) + 8 * ρ ^ (-η) * h ^ (s + 4 * ε) ≤ h ^ (s + ε)
  light : 50000 * ρ ^ (-η) * h ^ (10 * ε) ≤ h ^ (4 * ε) / 2
  row : 288 * ρ ^ (-η) * h ^ (3 * ε) ≤ 1
  points : 400 * h ^ ε ≤ 1
  point_upper : 16 * ρ ^ (-η) * h ^ (-6 * ε) ≤ (h / 2) ^ (-20 * ε)
  line_upper : 32 * ρ ^ (-η) * h ^ (-17 * ε) ≤ (h / 2) ^ (-20 * ε)
  point_cover : 100 * ρ ^ (-2 * η) ≤ (h / 2) ^ (-20 * ε)
  line_cover : 608400 * ρ ^ (-η) ≤ (h / 2) ^ (-20 * ε)
  retention : h ^ (21 * ε) ≤ (h / 2) ^ (20 * ε)
  support : 3 * (h / 2) ^ (s + 100 * ε) ≤ h ^ (s + 2 * ε)

end Submission.Obl.br3_rw_degree_controlled_collision_localization
