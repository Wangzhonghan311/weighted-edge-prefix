import TerminalClosed
import RoundSampleClosed

/- The two independent constructions discharge every premise of
   RealTree.conditional_target. Target itself lives in the sealed Spec. -/
namespace EdgePrefix
namespace RealTree
theorem roundClosed : RoundClaim :=
  RoundSample.roundClaim RoundSample.geometryClosed
end RealTree

theorem main : Target :=
  RealTree.conditional_target RealTree.terminalClosed RealTree.roundClosed

theorem gapMain : GapTarget := gap main

#print axioms RealTree.terminalClosed
#print axioms RealTree.roundClosed
#print axioms main
#print axioms gapMain
end EdgePrefix
