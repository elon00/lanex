import LeanVerify.Transitions
namespace LeanVerify
def lanexSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= lanexMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
