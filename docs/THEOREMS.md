# 問題と証明の対応表

各定理名から問題文の宣言、右欄から解答の証明へ移動できる。
証明間の関係は[証明の構成と検証](MODULES.md)を参照。

## 一般の形式近傍

[Solution/FormalNeighborhoods.lean](../Solution/FormalNeighborhoods.lean) を読み込むと、名前空間 `FormalNeighborhoods` に以下の定理が入る。

| 問題の宣言 | 証明ファイル |
|---|---|
| [`classification`](../Challenge/FormalNeighborhoods.lean#L293) | [標識付き同型類とテータ切断の双対の直積](../FormalNeighborhoods/Classification/Theorem.lean#L38) |
| [`formal_lift_iff`](../Challenge/FormalNeighborhoods.lean#L328) | [有限段と形式的延長の必要十分条件](../FormalNeighborhoods/Polar/Leading.lean#L154) |
| [`liftable_rigidity`](../Challenge/FormalNeighborhoods.lean#L346) | [法束の次数が 5 以上のときの剛性](../FormalNeighborhoods/Classification/Consequences.lean#L15) |
| [`harmonic_completion`](../Challenge/FormalNeighborhoods.lean#L459) | [補完の一意存在と調和座標との一致](../FormalNeighborhoods/Classification/Consequences.lean#L37) |

分類の証明は[境界を保つ同型の持ち上げ](../FormalNeighborhoods/Classification/Lift.lean)、
[一次の法方向の比較](../FormalNeighborhoods/Classification/Transport.lean)、
[標準形の比較](../FormalNeighborhoods/Classification/Standard.lean)と
[テータ基底による双対空間の表示](../FormalNeighborhoods/Classification/Dual.lean)を使う。

## 次数 9

[Solution/MockModularity.lean](../Solution/MockModularity.lean) を読み込むと、次数 9 の定理が名前空間 `DegreeNine` に入る。
深さ 0 の特徴づけ `shadowDepthLE_zero_iff` は任意の関数に適用でき、名前空間 `FormalNeighborhoods` にある。

### 復元と平面三次曲線

| 問題の宣言 | 証明ファイル |
|---|---|
| [`brackets_span`](../Challenge/MockModularity.lean#L312) | [Theta/BracketSpan.lean](../FormalNeighborhoods/DegreeNine/Theta/BracketSpan.lean#L26) |
| [`lifts_iff`](../Challenge/MockModularity.lean#L319) | [LiftCriterion.lean](../FormalNeighborhoods/DegreeNine/LiftCriterion.lean#L148) |
| [`plane_cubic`](../Challenge/MockModularity.lean#L360) | [Plane/Normalization.lean](../FormalNeighborhoods/DegreeNine/Plane/Normalization.lean#L105) |
| [`unique_next`](../Challenge/MockModularity.lean#L364) | [Consequences.lean](../FormalNeighborhoods/DegreeNine/Consequences.lean#L23) |
| [`unique_solution`](../Challenge/MockModularity.lean#L369) | [Consequences.lean](../FormalNeighborhoods/DegreeNine/Consequences.lean#L31) |
| [`reconstruction`](../Challenge/MockModularity.lean#L388) | [Consequences.lean](../FormalNeighborhoods/DegreeNine/Consequences.lean#L37) |
| [`compare_original`](../Challenge/MockModularity.lean#L394) | [Consequences.lean](../FormalNeighborhoods/DegreeNine/Consequences.lean#L44) |

### 縮約、正則性とテータ核

| 問題の宣言 | 証明ファイル |
|---|---|
| [`reduction`](../Challenge/MockModularity.lean#L410) | [Consequences.lean](../FormalNeighborhoods/DegreeNine/Consequences.lean#L52) |
| [`holomorphic`](../Challenge/MockModularity.lean#L415) | [Consequences.lean](../FormalNeighborhoods/DegreeNine/Consequences.lean#L59) |
| [`unary_theta`](../Challenge/MockModularity.lean#L448) | [Theta/Unary.lean](../FormalNeighborhoods/DegreeNine/Theta/Unary.lean#L30) |
| [`shadow_common_level`](../Challenge/MockModularity.lean#L460) | [Theta/HalfIntegral.lean](../FormalNeighborhoods/DegreeNine/Theta/HalfIntegral.lean#L199) |
| [`shadow_entry`](../Challenge/MockModularity.lean#L467) | [Theta/HalfIntegral.lean](../FormalNeighborhoods/DegreeNine/Theta/HalfIntegral.lean#L229) |
| [`shadow_translate`](../Challenge/MockModularity.lean#L472) | [Modular/Translation.lean](../FormalNeighborhoods/DegreeNine/Modular/Translation.lean#L127) |
| [`shadow_invert`](../Challenge/MockModularity.lean#L479) | [Shadow/Inversion.lean](../FormalNeighborhoods/DegreeNine/Shadow/Inversion.lean#L263) |

### 各成分の補完、変換則と深さ

| 問題の宣言 | 証明ファイル |
|---|---|
| [`scalar_unique`](../Challenge/MockModularity.lean#L518) | [Completion/Primitive.lean](../FormalNeighborhoods/DegreeNine/Completion/Primitive.lean#L89) |
| [`first_component`](../Challenge/MockModularity.lean#L523) | [Modular/Vector.lean](../FormalNeighborhoods/DegreeNine/Modular/Vector.lean#L22) |
| [`mock_component`](../Challenge/MockModularity.lean#L533) | [Completion/Component.lean](../FormalNeighborhoods/DegreeNine/Completion/Component.lean#L26) |
| [`vector_transformations`](../Challenge/MockModularity.lean#L552) | [Modular/Vector.lean](../FormalNeighborhoods/DegreeNine/Modular/Vector.lean#L30) |
| [`shadowDepthLE_zero_iff`](../Challenge/MockModularity.lean#L140) | [ModularForms/ShadowDepth.lean](../FormalNeighborhoods/ModularForms/ShadowDepth.lean#L58) |
| [`shadow_depth`](../Challenge/MockModularity.lean#L567) | [Shadow/Depth.lean](../FormalNeighborhoods/DegreeNine/Shadow/Depth.lean#L48) |
| [`second_component_nonholomorphic`](../Challenge/MockModularity.lean#L571) | [Shadow/Component.lean](../FormalNeighborhoods/DegreeNine/Shadow/Component.lean#L21) |

### Fourier 展開と先頭係数

| 問題の宣言 | 証明ファイル |
|---|---|
| [`fourier_expansion`](../Challenge/MockModularity.lean#L582) | [Fourier/Rationality.lean](../FormalNeighborhoods/DegreeNine/Fourier/Rationality.lean#L75) |
| [`fourier_2_0`](../Challenge/MockModularity.lean#L601) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L43) |
| [`fourier_2_1`](../Challenge/MockModularity.lean#L613) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L64) |
| [`fourier_3_0`](../Challenge/MockModularity.lean#L625) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L85) |
| [`fourier_3_1`](../Challenge/MockModularity.lean#L637) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L106) |
| [`fourier_4_0`](../Challenge/MockModularity.lean#L649) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L127) |
| [`fourier_4_1`](../Challenge/MockModularity.lean#L661) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L148) |
| [`fourier_4_2`](../Challenge/MockModularity.lean#L673) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L169) |
| [`fourier_5_0`](../Challenge/MockModularity.lean#L685) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L190) |
| [`fourier_5_1`](../Challenge/MockModularity.lean#L697) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L211) |
| [`fourier_5_2`](../Challenge/MockModularity.lean#L709) | [Fourier/Coefficients.lean](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean#L232) |
