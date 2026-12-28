module

public import Proof.MetricGeom

@[expose] public section

namespace MetricGeom.Audit
noncomputable section

def negLeft : Price 1 := fun w => if w 0 then -1 else 0
def negRight : Price 1 := fun w => if w 0 then 0 else -1

theorem negative_children : Retained 1 (1/2) (1/2) 1 negLeft negRight := by
  constructor <;> norm_num [mass, sum_children, jump, down_apply, charge, negLeft,
    negRight, child, Fintype.sum_unique]

theorem negative_gain : 1/6400 < rho 1 negLeft negRight -
    rho 1 (down negLeft) (down negRight) := negative_children.rho_gain

end
end MetricGeom.Audit
