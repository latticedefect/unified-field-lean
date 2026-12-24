import Vendor.Whole.Dec24.TransferCluster.OneSided
import Vendor.Whole.Dec24.TransferCluster.TorusCluster

set_option pp.coercions true
#check @RH.TransferCluster.torus_cluster
#check @RH.TransferCluster.sliceObs_reflection_nonneg
#check @RH.TransferCluster.uniformGap_cluster
#check @RH.TransferCluster.uniformGap_iff_oneSided
#check @RH.TransferCluster.uniformGap_of_oneSided
#check @RH.TransferCluster.gram_eq_chainZ
#check @RH.TransferCluster.hasSum_slicePair_eigen
#check @RH.TransferCluster.hasRatio_cluster
-- the hypothesis of torus_cluster is satisfiable
example : RH.OneBox.SmallBox 2 0 := RH.OneBox.smallBox_strong 2 le_rfl (by norm_num)
