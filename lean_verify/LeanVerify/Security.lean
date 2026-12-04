import LeanVerify.Invariants
namespace LeanVerify
theorem lanex_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : lanexMint st amt val = none := by
  simp [lanexMint, hLock]

theorem lanex_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * lanexUnitCostWei) : lanexMint st amt val = none := by
  unfold lanexMint
  simp [Nat.not_le_of_lt hUnder]

theorem lanex_zero_owner_rejected (st : ContractState) :
    lanexAcceptOwner st 0 = none := by
  simp [lanexAcceptOwner]
end LeanVerify
