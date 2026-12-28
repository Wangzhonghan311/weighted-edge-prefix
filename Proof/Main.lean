module

public import Proof.TerminalClosed
public import Proof.RoundSampleClosed

@[expose] public section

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

end EdgePrefix
