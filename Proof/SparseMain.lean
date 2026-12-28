module

public import Proof.Original
public import Proof.SparseReal

@[expose] public section

namespace EdgePrefix

theorem sparseMain : SparseTarget := sparse_of_target main

end EdgePrefix
