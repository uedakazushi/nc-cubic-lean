# 現在の状態

2026-12-27 / v1.36.0

## A-v66 の全39項目を Lean で証明

[原稿](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/poisson-cubic.tex) の定理7・命題15・補題12・系3・例2を対象とする。分類の19課題と新規45課題の計64課題すべてを証明した。新規45課題は原稿39項目を41課題に分け、さらに4補助課題を加えたもの。[課題台帳](../blueprint/tasks.json) には各課題の仮定と結論を点検した証明を登録した。

- [原稿39項目と最終型を照合](TYPE_REVIEW.md)し、各項目に原文の行と証明へのリンクを付けた。`Gradient`（大域正則列と低次関係）、`Linearize`（線形化）、`Pencil`（非退化な形式の存在）、`Lie`（台の半単純 Lie 代数）、`Quadratic`（二次 Lie 代数）、`ProjectiveRank`（直線商での階数）、[Blocks](../NcCubic/PaperBlocksCoordinates.lean)（ブロックの復元、各成分の座標環と空の直和の場合）、`Smooth`（二例の勾配）、`Minor`（線形化の階数と核）、`ZeroBlock`（平面制限零の下界と例）、`Thickening`（Fermat 型の厚化）、[Casimir](../NcCubic/PaperCasimir.lean)（斉次中心多項式と不変超平面）、[Represent](../NcCubic/PaperRepresentation.lean)（表示と一意な延長）、[Ideal](../NcCubic/PaperIdeal.lean)（退化イデアル層の等号）。
- [Euler](../NcCubic/PaperEuler.lean) のコホモロジーと二次係数の商、[Jacobi](../NcCubic/PaperJacobi.lean) の自己 Schouten 括弧と延長、[Normal](../NcCubic/PaperNormal.lean) の正規形・逆構成と両一般階数、[Log](../NcCubic/PaperLog.lean) の最高外積と対数微分、[Cover](../NcCubic/PaperCover.lean) の臨界被覆、[Nonelliptic](../NcCubic/PaperNonelliptic.lean) の節点型・尖点型固定成分を検証した。[検査する型](../NcCubic/Classical.lean) と [課題台帳](../blueprint/tasks.json) を参照。
- 補助課題 [BlockRank](../NcCubic/PaperBlockRank.lean) で錐・Euler 商・接超平面の階数が同じ稠密開集合で $2k$ になることを証明した。中心変数がない場合も含む。[階数最大の開集合での判定](../NcCubic/GenericRankOpen.lean) と [全域での反例](../NcCubic/GenericRankExample.lean) を示し、Euler 方向についての注記を訂正した。証明済みの一般階数の型に変更はない。[標準表示からの一般階数](../NcCubic/NormalRank.lean) は元の座標の全標準チャートにおける構造層の括弧の階数を与える。これを分類と一意延長の両方向に適用し、同じ基底で全ての括弧と階数を得る。
- `Log` は適合基底での [捻った微分形式の大域切断](../NcCubic/PaperLogSections.lean) の存在・非消滅と、各係数を指定したときの一意性を含む。Serre の捻りは周囲で N、最後の三次式を除くと N−3 である。後者の [超曲面への引き戻し](../NcCubic/PaperLogSectionsPullback.lean) を確認した。分母が可逆な開集合での [対数表示](../NcCubic/PaperLogSectionsDLog.lean) は切断の等号であり、中心がない場合の係数3を含む。
- [外積の消滅条件](../NcCubic/ExteriorRecursion.lean) と [接加群への射影](../NcCubic/ExteriorTangent.lean) は可換複素代数上で証明した。勾配イデアルの根基から法線を選び、[比座標の括弧](../NcCubic/DegeneracyBracket.lean) を照合した。[各標準開集合の全商環での判定](../NcCubic/DegeneracySheaf.lean) により、平面制限への仮定なしに三種類の斉次式が退化イデアル層を生成し、超曲面上では三次式を加えることを示した。
- 臨界被覆では実際の有限平坦射とファイバー積の普遍性、完全交叉の次数、次数付き Ext で定義した双対化層の同型を検証した。非楕円型では双対数上で接空間を求め、和の点を含む主開集合で平面への制限が同型になること、一般階数4とブロックの内在性を示した。
- [Bondal](../NcCubic/PaperBondal.lean) は、元のスキーム上で [与えられた切断の括弧から構成した退化イデアル層](../NcCubic/PaperBondalPower.lean) を使う。零構造と全ての許容階数を含め、次元 2j＋1 以上の既約成分の存在を証明した。[外積と交代式の比較](../NcCubic/PaperBondalCriterion.lean) と [閉像の等号](../NcCubic/PaperBondalComparison.lean) から、平面制限が特異または零でも一般階数未満で次元 2j＋1 の整な射影結合を元の退化スキームに閉埋め込みした。[Support](../NcCubic/PaperSupport.lean) は滑らかな平面制限の下で全退化台と零点スキームの余積分解を扱う。[元の切断からの構成](../NcCubic/PaperSupportOriginal.lean) と [ブロック分解からの構成](../NcCubic/PaperDegeneracyCanonical.lean) で元の閉埋め込みに沿う各因子の射も比較した。
- [第一積分の微分](../NcCubic/PaperFibres.lean) は重み付き射影空間の軌道表示で各チャートの解析性、微分の全射性、核と Poisson 分布の一致を与える。[重み付き Proj の閉点](../NcCubic/PaperFibresClosed.lean) と軌道を同定し、[第一積分の有理写像](../NcCubic/PaperFibresRational.lean) の優越性、底の次元と一般の値での最大階数部分の非空性を証明した。[任意の非零切断からの構成](../NcCubic/PaperFibresNormal.lean) は与えた閉埋め込み上で、正規形と両写像を同じ基底で与える。[構造射との両立](../NcCubic/PaperFibresOverRational.lean) と [複素点での値](../NcCubic/PaperFibresOriginal.lean) を検証した。重みが全て3の場合は [通常の射影空間との同型](../NcCubic/PaperFibresOrdinary.lean)、[超平面の埋め込み](../NcCubic/PaperFibresOrdinaryGeometry.lean) と [この超平面への優越的有理写像](../NcCubic/PaperFibresOrdinaryProjection.lean) と [複素数体上の可換図式](../NcCubic/PaperFibresOrdinaryDiagram.lean) も得た。[Integrals](../NcCubic/PaperIntegrals.lean) は最大階数部分における各ファイバーの連結成分と解析的なシンプレクティック葉を同定する。[Closure](../NcCubic/PaperClosure.lean) は一般の各葉の錐の消滅イデアルを計算し、射影空間と超曲面の双方で閉包の整性と次元、完全交叉であることを示した。
- [Threefold](../NcCubic/PaperThreefold.lean) は Fermat 三様体の一般葉と三次曲面、基底楕円曲線と長さ24の残余零点を扱う。[元の零点スキーム](../NcCubic/PaperThreefoldOriginal.lean) を楕円曲線と三つの局所環のスペクトルとの余積に一意に同定した。[Elliptic](../NcCubic/PaperElliptic.lean) は分離型四様体で反標準退化因子の正規性、特異点の台、両曲線に沿う重複度3と modular ベクトル場の非消滅を示した。[任意の閉埋め込みにおける構成](../NcCubic/PaperEllipticOriginal.lean) は元の切断から全ての退化イデアル層を計算する。標準開上の全素点での特異性の判定と、各体値零点で [実際の括弧の発散](../NcCubic/PaperEllipticOriginalModular.lean) も検証した。[特異スキームの標準開](../NcCubic/PaperSplitSingular.lean) は平面三次曲線のアフィン切片と長さ8の横断局所環のスペクトルの積である。
- [平面制限が零の一ブロック](../NcCubic/PaperFamilyResidual.lean) では、一般の方向に対して固定平面を除いた残余二次曲面が正則葉の閉包になる。方向の空間と三次超曲面の両方で稠密開集合を構成した。[階数3の残余二次曲面](../NcCubic/PaperFamilyResidualExample.lean) で無限遠切断だけが滑らかな例を検証した。中心変数があれば、平面制限の仮定なしに [飽和後に正則葉が選ぶ成分](../NcCubic/PaperFamilyResidualSelection.lean) を消滅イデアルと次元まで同定した。
- [Lifting.functions](../NcCubic/LiftingThickening.lean) は全成分が正次元の滑らかな閉中心の任意の厚みで大域関数が成分ごとの定数となることを示す。[障害群の同型](../NcCubic/LiftingQuotient.lean) は構造層の制限の核に対する右導来関手の境界写像から得た。[Lifting](../NcCubic/PaperLifting.lean) で任意の次数と消失次数に対する完全列、符号を指定した局所計算、障害の消滅と一意な持上げの同値、連結な場合の全単射を示した。[連結成分の次元による定式化と一意性](../NcCubic/LiftingCanonical.lean) も検証した。
- [全ての三次式の持上げ](../NcCubic/PaperSplitLiftPencil.lean) を一つの係数で表すと、二成分の三重消失はそれぞれ係数0と−1を要求する。[各正冪の一次コホモロジー](../NcCubic/PaperSplitLiftCohomology.lean) は一次元で、二乗のイデアル層に対する障害はこの同型で1に移る。
- [Obstruction](../NcCubic/PaperObstruction.lean) は二つの滑らかな三次曲線を閉埋込みし、その余積に沿う三重消失について障害が (0,1) の類になり、同時持上げが存在しないことを示した。
- [Vanishing](../NcCubic/PaperVanishing.lean) は滑らかな射影完全交叉について、次元 n が2以上、1 ≤ p < n、t ≤ p の範囲で Ω の p 次外冪を t だけ捻った層の大域切断が零になることを示した。
- [CI](../NcCubic/PaperCI.lean) は次元3以上で一次式を除いた滑らかな射影完全交叉について、非零双ベクトルの存在、非零正則 Poisson 構造の存在、次数列が空列・(2)・(3)・(2,2) のいずれかであることの三者同値を示した。十分性には Jacobi 行列式による一様な構成を使った。
- [Homogeneous](../NcCubic/PaperHomogeneous.lean) は次元2以上の滑らかな連結射影斉次多様体で、軌道写像の微分と大域ベクトル場の有限次元性を使い、非零の正則 Poisson 構造を構成した。
- [Toric](../NcCubic/PaperToric.lean) は次元2以上のトーリック多様体で特異点を許して構造層上の非零の Poisson 括弧と双ベクトルを構成した。
- [ZeroCI](../NcCubic/PaperZeroCI.lean) は残余零点の完全交叉、次元、次数、双対化層を扱う。固定した平面制限の下で各臨界交叉の一般の滑らかさと、正次元の個々の滑らかな交叉の既約性を証明した。
- [Hessian](../NcCubic/PaperHessian.lean) は三次四様体で一般階数4の存在、二つの滑らかな平面三次式への分離、周囲の Hessian 階数3以下の軌跡が平面を含むことの同値と全構造の純楕円性を与える。[全 Hessian に対する自己共役行列](../NcCubic/HessianRankTest.lean) に階数3のものがあることも同値と示し、[線形座標変換での共役と冪等元の階数の保存](../NcCubic/HessianChange.lean) を確認した。
- 補助課題 [Family](../NcCubic/PaperFamily.lean) は族の双ベクトルと Jacobi 方程式について任意の底変換と射影線形群の作用を検証した。[射影線形安定化子](../NcCubic/PaperFixedFunctor.lean) は有限エタールである。N≧5 での [自己同型の線形化](../NcCubic/Polar.lean) を、[錐上の行列分解](../NcCubic/PolarDepthSplit.lean) から証明した。[自己同型群関手の表現](../NcCubic/PaperAutRepresented.lean) によって任意の複素スキーム上の有限定数群の切断と幾何学的自己同型を同定し、[作用と押し出しの一致](../NcCubic/PaperAutGlobal.lean) も検証した。
- [固定した X の階数2](../NcCubic/GenericFixed.lean) では一般階数と分解可能性の同値、被約な射影像のイデアルと Grassmann 多様体の Plücker イデアルの一致を検証した。[Generic](../NcCubic/PaperGeneric.lean) は二つのブロック間の混合 Hessian が消える三次式を係数空間の真の閉集合に含め、一般の X で高階数を排除した。
- [Reducible](../NcCubic/PaperReducible.lean) で可約な Hessian を持つ滑らかな三次四様体の例を構成した。自己共役な冪等元の階数を全て求め、一般階数4の Poisson 構造を排除した。
- 補助課題 [Numbers](../NcCubic/FermatDimensions.lean) は次元式の算術。[成分数定理の第1項](../NcCubic/PaperFermatScheme.lean) は固定 Fermat スキームについて集合分割との全単射、各成分の被約化と Grassmann 錐の積、次元と一般階数、原点除去前後の個数を証明した。[第2項](../NcCubic/PaperFermatStack.lean) は固定商スタックの成分と、各部が3以上の整数分割との全単射を証明した。母関数の係数と成分数は等しく、零構造を除いても同じ整数分割で添字付けられる。[第3項](../NcCubic/PaperRelativeCount.lean) は相対商の一般階数による分類と各次元を与える。これで成分数定理の3項全てを証明した。
- [集合分割の指数型母関数](../NcCubic/PaperFermatEGF.lean) を任意の標数零の体上で証明した。5 ≤ N ≤ 12 で [固定スキームの計数](../NcCubic/PaperFermatSchemeTable.lean) と [整数分割の個数](../NcCubic/PaperFermatShapeTable.lean) を検算した。[三次四様体](../NcCubic/PaperFermatSixStacks.lean) では固定スキームの11成分のうち10成分が固定商の同じ成分に移る。相対商の二成分の次元は 30 と 4。
- [原典の成分数比較表](../NcCubic/PaperFermatTable.lean) の8行を、[固定スキームの一般階数別の成分](../NcCubic/PaperFermatRankTable.lean) と二つの商の成分の濃度で照合した。[N = 9](../NcCubic/PaperFermatNine.lean) では一般階数4の210成分が固定商の二成分の上で84個と126個に分かれる。[固定商から相対商への写像](../NcCubic/PaperFermatFibre.lean) で、階数層の逆像が固定商の成分で稠密となる条件を整数分割の部分数で特徴づけ、成分集合の全射を得た。[一般三次の固定スキームと固定商の既約性](../NcCubic/PaperFixedGeneric.lean) も証明した。
- [相対族の階数別軌跡](../NcCubic/PaperRelativeDimension.lean) は商を取る前の三次式と三重ベクトルの対について、既約性と Krull 次元を検証した。[成分の分類](../NcCubic/PaperRelativeComponents.lean) は閉包の非包含と零切断の包含を示し、[零切断を除いた後](../NcCubic/PaperRelativePunctured.lean) も成分数が ⌊N/3⌋ であることを確認した。[相対商スタックの階数層](../NcCubic/PaperStackRelativePoints.lean) は局所閉で、それぞれの閉包が成分となり、零構造の補集合でも同じ添字が使える。複素点では [超曲面上の Poisson 括弧の一般階数](../NcCubic/PaperStackRelativeRank.lean) が各層を特徴付ける。[被覆するエタール切片があるときの次元公式](../NcCubic/StackQuotientChartDimension.lean) を商の任意の局所閉部分集合で証明した。[成分への適用](../NcCubic/PaperStackRelativeDimension.lean) は両方の表示で商の位相空間の Krull 次元を与える。[階数層とその閉包の次元](../NcCubic/PaperStackRelativeStratumDimension.lean) はともに原典の二項係数の式になる。
- [相対族に作用する群](../NcCubic/PaperRelativeSchemeSmooth.lean) の滑らかさ、有限型性、幾何学的既約性、次元 N² を証明した。スキームの亜群について [軌道空間への開全射](../NcCubic/StackQuotientOrbit.lean) と [fppf 商のスタック化](../NcCubic/StackQuotientActual.lean) を構成した。[商スタックの点と軌道の同相](../NcCubic/StackQuotientHomeo.lean) と [固定商の成分と成分軌道の対応](../NcCubic/PaperFixedPoints.lean) も証明した。[Stacks 04TK からの代数的モデルの構成](../NcCubic/StackQuotientAlgebraic.lean) を [固定商の証明](../NcCubic/PaperFixed.lean) に使い、[命題の全結論](../NcCubic/PaperFixedStatement.lean) を得た。
- [代表間の矢の比較](../NcCubic/PaperRelativePGLComparison.lean) は任意の複素代数上で射影線形群の作用と整合する。[始点・終点の不分岐性](../NcCubic/StackQuotientRelativePair.lean) を、三次式と対の両方で示した。[指定点](../NcCubic/PolarRelativeDiscrete.lean) と [残余 gerbe の表示](../NcCubic/PolarRelativeGerbe.lean) に沿う引戻しを対象・矢のスキームで検証した。同じサイトで [商の二つの 2-ファイバー](../NcCubic/PolarRelativeStack.lean) を、それぞれ Poisson スキームと自己同型群による固定商と同定した。残余 gerbe の本質像は fppf 局所的に指定した三次式と同型になる対象全体である。
- [射影化による二つの同値](../NcCubic/PaperRelativePGLStacks.lean) が忘却射と 2-ファイバー積を作ることを確認した。[代表の射影化](../NcCubic/PaperRelativePGLFinite.lean) は相対次元 1、射影線形群による作用亜群の始域射は相対次元 N²−1 の滑らかな射である。[三次式の点の上のファイバー](../NcCubic/PolarRelativeFibrePoint.lean) は固定商の点と全単射になる。
- [商の小さいモデルでの自己引戻し](../NcCubic/StackQuotientSelfIntersection.lean) と [局所的な持上げ](../NcCubic/StackQuotientLocalLifts.lean) から、代数性の下で [標準射の滑らかさと全射性](../NcCubic/StackQuotientRelativeAtlas.lean) を導いた。[点の位相](../NcCubic/StackQuotientStandard.lean) は Stacks 04Y8 と一致する。[表現可能な層の圏からスキームの圏への比較](../NcCubic/StackQuotientSchemeAtlas.lean) により、[全射エタールな表示からの DM 判定](../NcCubic/StackQuotientDMTest.lean) を得た。代数的モデルを与えると、[有限型性](../NcCubic/PaperAutStackChart.lean) と、[始域射がエタールな場合](../NcCubic/StackQuotientEtaleDM.lean) または [被覆するエタール切片がある場合](../NcCubic/StackQuotientCoverDM.lean) の DM 性が従う。固定商では Stacks 0426 を使い [有限エタール全射のアトラス](../NcCubic/PaperFixedAtlas.lean) を得た。[像の逆像が群の移す部分集合の和になること](../NcCubic/PaperFixedImages.lean) はモデルを選ばずに示した。
- 射影線形群による商の [被約な階数層](../NcCubic/PaperRelativePGLReducedQuotients.lean) を構成し、[成分での稠密開性、非包含と超曲面上の階数](../NcCubic/PaperStackRelativeGeneric.lean) を示した。Stacks 06N3 の [切片の構成](../NcCubic/StackQuotientSliceExistence.lean) により [第3項の全主張](../NcCubic/PaperRelativeCountStatement.lean) を証明した。商の各階数層、その被約な商と成分について [両表示での次元の一致](../NcCubic/PaperRelativeCountDimension.lean) を確認した。[二つの商における被約な局所閉部分スタック](../NcCubic/PaperRelativeReduced.lean) も構成した。
- 射影線形群でも直接、[二つの 2-ファイバー](../NcCubic/PolarRelativePGLStack.lean)、[代数的モデルでの残余 gerbe の包含と引戻し](../NcCubic/PolarRelativePGLFibreData.lean)、[安定化群の閉はめ込みと自己同型の層の表現](../NcCubic/PolarRelativePGLAut.lean) を検証した。[任意の複素点に沿う 2-ファイバー](../NcCubic/PolarRelativePGLArbitrary.lean) の同定、[忘却射の忠実性と局所有限型性](../NcCubic/PaperAutStackProjectiveMap.lean) および [アフィン性の降下](../NcCubic/PaperAutStackAffine.lean) を得た。
- [相対商の定理](../NcCubic/PaperRelativeStatement.lean) では、射影線形群の作用と [座標変換による押し出し](../NcCubic/PaperRelativePGLChangeGeometry.lean) の一致、全ての小さい代数的モデルでの [忘却射](../NcCubic/PaperRelativeForget.lean) と [二つの 2-ファイバー](../NcCubic/PaperRelativeFibres.lean) を一つの型にまとめた。[06MT・06MU の残余 gerbe](../NcCubic/PolarRelativePGLResidualFibres.lean) と [自己同型層の比較](../NcCubic/PolarRelativePGLIsotropy.lean) を加え、[標準的な写像との一致](../NcCubic/PolarRelativePGLCanonical.lean) も確認した。[対の複素点の全て](../NcCubic/PolarRelativePointLift.lean) に三次式と Poisson 構造での代表があり、[忘却射による自己同型の像](../NcCubic/PolarRelativePointInertia.lean) は Poisson 構造を保つ自己同型全体である。異なる三次式も許し、[対の作用亜群の矢と Poisson 同型の全単射](../NcCubic/PaperRelativeIsoPairs.lean) を複素数体上で与えた。この対応を [任意の複素点の間の矢](../NcCubic/PaperRelativeArrows.lean) へ移し、合成・逆射も照合した。[04Y5 による表現可能性](../NcCubic/PaperAutStackFaithful.lean) を [射影表示の忘却射](../NcCubic/PaperAutStackMaps.lean) に適用し、[相対商の証明](../NcCubic/PaperRelative.lean) を終えた。
- [族の同型の線形化](../NcCubic/PaperRelativeLinear.lean) は相対商の定義にある分類の説明を補う。二つの三次式が変動し、基底が非被約でもよい。[局所環上](../NcCubic/PolarMovingFinal.lean) では全ての同型が座標変換から来る。行列と三次式の倍率の組は [一意な中心スカラー](../NcCubic/PolarSpreadFaithful.lean) を掛ける違いしかなく、[対の矢](../NcCubic/PolarMovingGeometric.lean) は括弧を保つ同型と全単射になる。任意の複素代数上では [有限主開被覆](../NcCubic/PolarNeighborhoodCover.lean) 上でこの行列表現が存在する。
- [作用の矢と対の同型](../NcCubic/PolarSpreadGlobal.lean) は任意の複素代数上で全単射になり、合成と底変換に整合する。[三次式](../NcCubic/PaperRelativeSiteCubics.lean) と [対](../NcCubic/PaperRelativeSitePairs.lean) の各商の小さいモデルにこの対応を移した。サイトのアフィンな対象上で代表を選ぶと、[忘却射](../NcCubic/PaperRelativeSiteForget.lean) は端点の比較同型を通して同じスキーム同型を返す。[任意の対象の局所表示](../NcCubic/PaperRelativeLocalFrames.lean) はアフィンな fppf 被覆で得られる。これらは相対商の定義を説明する補足で、39項目の件数には加えない。

## 今回の検証

- Lean 4.35.0 と固定依存を使用。`bash scripts/check.sh --classical-check` は403定理の宣言、取り込んだ NcCubic の18510宣言の推移的公理監査を通過。許容公理は propext、Classical.choice、Quot.sound のみ。型と原稿の照合は AI による点検で、共同研究者の承認や外部査読は推定しない。
- `python3 scripts/check_blueprint.py --source ../poisson-cubic` で入力13件の SHA-256 と39項目の抽出結果を照合。静的な全1650モジュールの検査、64課題・100依存辺と Verso の照合に成功。`bash scripts/check.sh --complete` に合格。登録した530定理と推移的な公理依存を検査した。全体で18633宣言を監査した。Linux のファイルマッピング上限に対し、[Lake の標準的な読み込み](STACKS_RUNTIME.md) を用いた。
- [追加のカーネル検査](STACKS_RUNTIME.md) では `90ce9f1` から追加・変更した証明モジュール28件の303宣言（うち200定理）を2組に分け、スキップなしで再検証した。一括方式は生成補題の名前の衝突で停止しており、この追加検査の成功範囲は全ライブラリに及ばない。
- 原典の二つの検算スクリプトは有理数上で成功。節点型・尖点型の階数33と指定小行列式、可約 Hessian 例の対称化行列を再現した。前二例の行列式は Lean でも整数上で検証した。Hessian の例では複素数上で自己共役行列の空間全体を求めた。
- 日本語主原稿の LuaLaTeX 組版、43ページの PDF と SyncTeX を確認。証明・文書の版 `affbb8d` で `bash scripts/check.sh --normal-form` と `lake build` に合格した。分類19課題に加え、Stacks アダプターの2宣言も監査した。Verso の古典論文の章は文書処理の上限を引き上げ、生成時に限り `NC_CUBIC_VERSO_SMALL_REGIONS=1` を指定した。HTML 12ページの1,491リンク、全64節点・100辺、Blueprint の PDF 36ページを確認した。未解決リンク、欠字、行のはみ出しはなかった。

## 分類の参照版で証明した範囲

`NcCubic.theorem113 : NcCubic.Geometry.GeometricClassificationStatement`
を [Completion.lean](../NcCubic/Completion.lean) で証明した。
滑らかな複素射影三次超曲面上の任意の非零Poisson双ベクトルを対象とし、
ブロック正規形と逆方向をともに結論する。表示・同型・持上げ・比較を追加仮定にしない。
最終型と実際の証明依存は、原論文に対する独立レビューを通過した。

### 分類の内訳

19課題（P0–P5・P6a・P6b・L0–L5・A・G0–G2・T）すべてが完了した。

- 多項式・Lie理論：gradientのKoszul完全性、JacobiとHessian互換性、
  基点自由な形式族からの非退化形式、supportの半単純Lie分解、元のtrivectorの正規化、
  三次式のブロック分解、逆方向のJacobiを証明した。
- アフィン分類：`theorem113_affine : AffineClassificationStatement`。
  Bertiniの代わりに最大階数・行列式pencilを使う。分類の証明では大域正則列を仮定せず、
  局所Cohen–Macaulay性とKoszulの局所大域接続を使う。
- G0：実際のEuler列・twistのコホモロジー消滅からambientへ持ち上げ、
  元のEuler商の大域切断上の全射性から二次切断を得る。
  全開集合上の括弧比較と法線方向の消滅、Euler補正・高次Koszul完全性から定数trivectorを得る。
  `exists_standardRepresentative` は任意の双ベクトルの標準表示の存在を証明する。
- G0の線形同型：`hypersurfaceBivectorEquiv` と
  `hypersurfaceExteriorBivectorEquiv` を構成した。後者の始域は元の外積三乗であり、
  終域は実際の大域双ベクトル切断をその複素係数作用で見た加群である。
  順写像・逆写像の標準表示と全開集合上の括弧の式を証明した。
- G1：超曲面の全開集合上のJacobiからEuler∧Jacobiatorの係数可除性を導き、
  斉次商・divergence・Euler恒等式・定数syzygy消滅から全多項式Jacobiを得る。
  実際の標準括弧について両方向の同値を証明した。
- G2：scheme smoothnessと孤立gradient条件を比較し、次数0チャート環・局所化・超曲面商環の
  括弧を全構造層へ降下した。標準外積双対射の行列式公式と同型性、
  実際の双ベクトルと誘導括弧の相互回収・単射性を証明した。
- T：任意の切断を標準表示し、Jacobi比較からアフィン分類へ適用する。
  逆方向では標準同型を使い、正規形から実際の非零Poisson双ベクトルを構成する。

site側とnative側の直和・外積の比較は、一般のschemeで証明した標準同型を使う。
構造射の表記を変える移送は実際の射の等式による線形移送であり、全開集合上の括弧を保存する。
未証明の表示や比較を隠したtypeclass・oracleは使わない。

### 参照版との対応

対象は代数的なscheme上の接層外積の大域切断で、Poisson条件は標準的な誘導双導分の
全開集合上のJacobi恒等式で定義する。これは標数0でSchouten自己括弧の消滅と同値になる
通常の定義選択であり、原定理の代数的な分類対象は変更しない。
別個のSchouten演算やその同値定理、解析的切断・GAGA比較のLean実装は主張しない。
量子化・一般階数・退化スキーム・moduliも定理第3項の完成範囲に含めない。

### 参照版の検証記録

2026-11-13 の記録では全体ビルド、分類の完成判定、299モジュール・3242宣言の公理監査・127課題宣言の検査、Stacks アダプター2宣言の監査、19ノードの Verso HTML と PDF の生成に成功した。現在の分類判定は `bash scripts/check.sh --normal-form`。再現手順は [README](../README.md)、TeX 環境の補足は [TEX_RUNTIME](TEX_RUNTIME.md) を参照。
