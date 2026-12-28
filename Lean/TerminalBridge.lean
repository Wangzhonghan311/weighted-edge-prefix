import SiblingPay
import ScalePay
import Conditional
namespace EdgePrefix.RealTree
theorem via_plan (H : SiblingPay.Analysis) : TerminalClaim := by
  apply all_scales
  intro m n k v p L b u f g hg hb hd M hm
  exact SiblingPay.one_scale H u f g hg hb hd M hm
theorem via_both (H : SiblingPay.Analysis) (r : RoundClaim) : Target :=
  conditional_target (via_plan H) r
#print axioms via_plan
#print axioms via_both
end EdgePrefix.RealTree
