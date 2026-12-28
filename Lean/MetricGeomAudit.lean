import MetricGeom
namespace MetricGeom.Audit
noncomputable section

def negLeft : Price 1 := fun w => if w 0 then -1 else 0
def negRight : Price 1 := fun w => if w 0 then 0 else -1

theorem negative_children : Retained 1 (1/2) (1/2) 1 negLeft negRight := by
  constructor <;> norm_num [mass, sum_children, jump, down_apply, charge, negLeft,
    negRight, child, Fintype.sum_unique]

theorem negative_gain : 1/6400 < rho 1 negLeft negRight -
    rho 1 (down negLeft) (down negRight) := negative_children.rho_gain

#print axioms negative_children
#print axioms negative_gain
end
end MetricGeom.Audit

#print axioms MetricGeom.mass_nonneg
#print axioms MetricGeom.gap_nonneg
#print axioms MetricGeom.gap_self
#print axioms MetricGeom.gap_symm
#print axioms MetricGeom.gap_eq_zero
#print axioms MetricGeom.gap_tri
#print axioms MetricGeom.gap_le
#print axioms MetricGeom.area_nonneg
#print axioms MetricGeom.area_self
#print axioms MetricGeom.area_symm
#print axioms MetricGeom.area_le
#print axioms MetricGeom.area_le_gap
#print axioms MetricGeom.wedge_identity
#print axioms MetricGeom.area_tri
#print axioms MetricGeom.push_sub
#print axioms MetricGeom.push_weight
#print axioms MetricGeom.push_comp
#print axioms MetricGeom.mass_push
#print axioms MetricGeom.gap_push
#print axioms MetricGeom.mixed_le
#print axioms MetricGeom.area_push_le_mixed
#print axioms MetricGeom.area_push
#print axioms MetricGeom.gap_le_B
#print axioms MetricGeom.B_nonneg
#print axioms MetricGeom.B_self
#print axioms MetricGeom.B_symm
#print axioms MetricGeom.B_le_four
#print axioms MetricGeom.B_le_three
#print axioms MetricGeom.B_tri
#print axioms MetricGeom.B_push
#print axioms MetricGeom.f_nonneg
#print axioms MetricGeom.f_mono
#print axioms MetricGeom.f_le
#print axioms MetricGeom.f_lower
#print axioms MetricGeom.f_identity
#print axioms MetricGeom.f_tri
#print axioms MetricGeom.rho_self
#print axioms MetricGeom.rho_symm
#print axioms MetricGeom.rho_nonneg
#print axioms MetricGeom.rho_lower
#print axioms MetricGeom.rho_upper
#print axioms MetricGeom.rho_eq_zero
#print axioms MetricGeom.rho_tri
#print axioms MetricGeom.rho_push
#print axioms MetricGeom.ofChildren_apply
#print axioms MetricGeom.ancestor_child
#print axioms MetricGeom.sum_children
#print axioms MetricGeom.ancestor_comp
#print axioms MetricGeom.push_id
#print axioms MetricGeom.project_self
#print axioms MetricGeom.project_comp
#print axioms MetricGeom.project_children
#print axioms MetricGeom.ancestor_pad
#print axioms MetricGeom.project_extend
#print axioms MetricGeom.earlier_extend
#print axioms MetricGeom.mass_extend
#print axioms MetricGeom.mass_observe
#print axioms MetricGeom.observe_comp
#print axioms MetricGeom.D_mono
#print axioms MetricGeom.N_mono
#print axioms MetricGeom.D_lower
#print axioms MetricGeom.D_upper
#print axioms MetricGeom.D_at
#print axioms MetricGeom.N_at
#print axioms MetricGeom.geometry
#print axioms MetricGeom.sampled
#print axioms MetricGeom.sampled_curve
#print axioms MetricGeom.validGrid
#print axioms MetricGeom.rounded
#print axioms MetricGeom.down_apply
#print axioms MetricGeom.down_ofChildren
#print axioms MetricGeom.jump_ofChildren
#print axioms MetricGeom.down_charge
#print axioms MetricGeom.jump_bounds
#print axioms MetricGeom.mass_change
#print axioms MetricGeom.mass_scale
#print axioms MetricGeom.weighted_change
#print axioms MetricGeom.affine_change
#print axioms MetricGeom.Retained.jump_pos
#print axioms MetricGeom.Retained.coeff
#print axioms MetricGeom.Retained.gap_bounds
#print axioms MetricGeom.determinant_loss
#print axioms MetricGeom.normalized_gain
#print axioms MetricGeom.down_rescale
#print axioms MetricGeom.mass_rescale
#print axioms MetricGeom.jump_rescale
#print axioms MetricGeom.area_rescale
#print axioms MetricGeom.f_loss
#print axioms MetricGeom.Retained.area_gain
#print axioms MetricGeom.Retained.B_gain
#print axioms MetricGeom.Retained.rho_gain
#print axioms MetricGeom.Retained.endpoints
#print axioms MetricGeom.Retained.terminal_endpoints
