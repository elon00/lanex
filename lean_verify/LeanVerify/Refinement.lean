import LeanVerify.Correctness
namespace LeanVerify
def lanexInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (lanexMint lanexInit 2 (2 * lanexUnitCostWei)).isSome = true := by decide
example : lanexMint { lanexInit with locked := 2 } 1 lanexUnitCostWei = none := by decide
example : lanexAcceptOwner lanexInit 0 = none := by decide
end LeanVerify
