module

public import Proof.SiblingPay
public import Proof.ScalePay
public import Proof.Conditional

@[expose] public section

namespace EdgePrefix.RealTree
theorem via_plan (H : SiblingPay.Analysis) : TerminalClaim := by
  apply all_scales
  intro m n k v p L b u f g hg hb hd M hm
  exact SiblingPay.one_scale H u f g hg hb hd M hm
theorem via_both (H : SiblingPay.Analysis) (r : RoundClaim) : Target :=
  conditional_target (via_plan H) r
end EdgePrefix.RealTree
