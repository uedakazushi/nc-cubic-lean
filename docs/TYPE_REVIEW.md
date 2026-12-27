# A-v66 の原典と Lean の最終型の照合

2026-12-27 / v1.36.0

[固定した古典論文](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/poisson-cubic.tex) の本文と付録を対象に、原文の仮定・量化・結論と Lean の定義を照合した。各見出しの下に原文、命題の定義、最終証明へのリンクを置いた。補助課題は原典の件数に含めない。

| 区分 | 項目数 | Lean の課題数 |
|---|---:|---:|
| 本文と付録の定理・命題・補題・系・例 | 39 | 41 |
| 一般階数、次元の算術、第一積分、相対 Jacobi スキームの補助課題 | — | 4 |
| [分類の参照版](../paper/source.json) の定理1.1(3) | — | 19 |
| 合計 | 39 | 64 |

原典の成分数定理は、固定スキーム、固定商、相対商の三項を全て証明して一件となる。以下で扱う45課題の型は `NcCubic.Paper` 名前空間にあり、証明は [Classical](../NcCubic/Classical.lean) から読み込める。分類の19課題については [分類の型照合](STATUS.md#分類の参照版で証明した範囲) と [幾何学的な完成](../NcCubic/Completion.lean) を参照されたい。

本資料は AI による意味の点検である。[原典の固定情報](../paper/poisson-cubic.json) に対するファイルの一致、[台帳](../blueprint/tasks.json) の証明と最終型の一致、公理の検査の結果は [検証状況](STATUS.md) にまとめた。共同研究者による確認や外部査読の有無はこの点検からは分からない。

## 読み方

- 複素数体上で議論する。「一般」は指定されたパラメータ空間の稠密開集合での条件を表す。葉の連結性・局所座標には複素解析の位相を使う。
- 生成イデアル、イデアル層、台の閉集合、複素点集合のどれを比較するかを区別した。特に族の括弧と退化スキームには任意の試験環を用いる。
- 条件付き補題を経由する場合、最終型がその前提を課していないこと、必要な構造が存在することを確認した。独立の補足定理は対応する項目の中で名前を挙げる。

## 勾配、射影化と標準表示

原典の $N$ は変数の個数である。$n$ が超曲面の次元なら $N=n+2$、周囲の射影空間の次元なら $N=n+1$ と読み替える。主たる範囲は $N\ge5$。固定の埋め込みを使う型では、定義イデアルが三次式 $F$ の生成する主イデアルであること、$F\ne0$ と滑らかさを仮定する。[標準的な閉埋め込み](../NcCubic/Geometry/CanonicalHypersurface.lean) については定義イデアルの等号と滑らかさの判定を確認できる。

### 勾配の正則列

[lem:pg-gradient](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L26-L30) ／ [GradientStatement](../NcCubic/PaperGradient.lean#L110) ／ [gradient](../NcCubic/PaperGradient.lean#L118)

偏導関数の全列について多項式環上の正則列と `Koszul.IsKoszulRegular` を同時に課す。後者は縮約を微分とする Koszul 複体の正次数のホモロジーの消滅である。低次の関係については全次数が1以下の任意の係数を許す。斉次一次式に限っていない。

### 射影Euler商

[lem:pg-euler](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L51-L65) ／ [EulerStatement](../NcCubic/PaperEuler.lean#L69) ／ [euler](../NcCubic/PaperEuler.lean#L82)

消滅は相対微分層の双対の外積二乗を $-3$ だけ捻り、大域切断の右導来関手の次数0と1に対する `IsZero` で表す。[QuadraticFields](../NcCubic/PaperEulerCoefficients.lean) は $S_2\otimes\bigwedge^2 V$ で、分母は $S_1\otimes V$ との Euler 外積の像である。商から大域切断への線形同型は、各代表を射影化したときと全開集合上の括弧が一致する。

### 任意の切断と一意な延長

[prop:pg-represent](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L91-L99) ／ [RepresentStatement](../NcCubic/PaperRepresentation.lean#L36) ／ [represent](../NcCubic/PaperRepresentation.lean#L47)

定義域は実際の三次外冪、値域は接双ベクトル層の大域切断を複素係数に制限したもの。線形同型の値について、[HasStandardRepresentative](../NcCubic/Geometry/GeometricStatement.lean) は全開集合の正則関数の全ての対に対して $dF$ による縮約と射影化の公式を要求する。`Extends` は周囲の外積二乗の引戻しの中で、制限と閉埋め込みの微分による像が一致する条件である。延長の一意存在に Jacobi 恒等式は不要である。

### JacobiとSchouten括弧

[prop:pg-jacobi-extension](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L197-L201) ／ [JacobiStatement](../NcCubic/PaperJacobi.lean#L63) ／ [jacobi](../NcCubic/PaperJacobi.lean#L79)

`Schouten.bivectors` は構造層上の交代三重導分で、自己括弧が零であることと全ての開集合上の Jacobi 恒等式が同値である。各三重ベクトルに対してこれを錐上の `Schouten.coefficients` の自己括弧の消滅と比較する。次に超曲面上の任意の Poisson 双ベクトルを取り、延長の一意存在とその Poisson 性を結論する。

## 線形化、ブロックと一般階数

### Hessianによる線形化

[lem:pg-linearize](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L267-L271) ／ [LinearizeStatement](../NcCubic/PaperLinearize.lean#L26) ／ [linearize](../NcCubic/PaperLinearize.lean#L36)

任意の $P\in\bigwedge^3V$ を取り、錐上の対称二階微分の全ての値が [compatibleForms](../NcCubic/HessianCompatibility.lean) に入ることと、錐の括弧の Jacobi 恒等式を同値にする。適合条件は四つの共変ベクトルについての巡回三項と対称性を使う。基点自由性は各 $w\ne0$ に対して Hessian の線形写像の像に $H(w,w)\ne0$ となる形式を取る条件である。

### 非退化な形式の選択

[lem:pg-nondegenerate-pencil](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L297-L301) ／ [PencilStatement](../NcCubic/PaperPencil.lean#L13) ／ [pencil](../NcCubic/PaperPencil.lean#L20)

複素有限次元空間と双線形形式の任意の部分空間を対象とする。全ての元の対称性と各非零ベクトルでの基点自由性を仮定し、その部分空間に非退化な元を一つ得る。零次元も許す。

### 完全かつ中心零のLie代数

[lem:pg-basepoint-free-lie](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L318-L332) ／ [LieStatement](../NcCubic/PaperLie.lean#L163) ／ [lie](../NcCubic/PaperLie.lean#L174)

完全性を導来列の第1項が全体であること、中心の消滅を `center ℂ L = ⊥` としている。対称性と基点自由性を形式の線形空間に課し、四変数の式は $([a,b],[c,d])$、$([b,c],[a,d])$、$([c,a],[b,d])$ の順の和である。結論は $\mathfrak{sl}_2(\mathbb C)$ の有限直和との Lie 代数同型の存在で、零代数のとき、かつそのときに限り直和は空になる。

### 三重ベクトルの分解

[lem:pg-quadratic-lie](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L401-L405) ／ [QuadraticStatement](../NcCubic/PaperQuadratic.lean#L78) ／ [quadratic](../NcCubic/PaperQuadratic.lean#L87)

一般の $N$ と $P$ について適合形式の基点自由性だけを課す。部分空間族の独立性を `iSupIndep` で表す。各部分の次元が3であり、その三次外冪の元が非零で、包含の外冪による像の和が $P$ に等しい。$P=0$ と空和が同値であり、部分空間の和が周囲の空間全体になるとの仮定は置かない。

### 直線商での階数

[lem:pg-projective-rank](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L457-L468) ／ [ProjectiveRankStatement](../NcCubic/Classical.lean#L1362) ／ [projectiveRank](../NcCubic/Classical.lean#L1369)

体上の有限次元空間で、双ベクトルを $\varphi(b\varphi)=0$ である写像 $V^*\to V$ として表す。一次元部分空間 $L$ による商写像とその双対で挟んだ写像が商上の双ベクトルになる。$L$ が像に含まれる場合だけ階数が2下がる。

### ブロックごとの像とEuler方向

補助課題 ／ [BlockRankStatement](../NcCubic/PaperBlockRank.lean#L13) ／ [blockRank](../NcCubic/PaperBlockRank.lean#L30)

錐での階数と像を、勾配が零のブロックも含めて点ごとに計算する。斉次多項式が非零となる開集合の非空性と、多項式の消滅による稠密性を `Generically` が表す。周囲の空間と超曲面のそれぞれで、Euler 商での像と超曲面への制限を比較して階数 $2k$ を得る。

Euler 方向が像の外にあるという条件の開性は、ブロックの階数を固定した場所で使う。[一般階数の開集合](../NcCubic/GenericRankOpen.lean) と [全域での反例](../NcCubic/GenericRankExample.lean) により、この条件に関する旧注記の範囲を訂正した。正規形定理の一般階数の主張は変わらない。

### 一般階数を含む正規形

[thm:pg-normal](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L476-L492) ／ [NormalStatement](../NcCubic/PaperNormal.lean#L56) ／ [normal](../NcCubic/PaperNormal.lean#L67)

[BlockData](../NcCubic/NormalData.lean) は $k\ge1$、$N=3k+m$、基底、共通の中心変数をもつ斉次三次式の族と和の等号からなる。体積三重ベクトルの和はデータから作る。`Formulas` は三つの巡回座標式、異なるブロック間と中心の括弧が零となること、任意の多項式の括弧の座標変換を含む。

任意の非零 Poisson 切断に対してこの表示が存在し、逆にどのデータにもその表示をもつ非零 Poisson 切断がある。`NormalDisplay` は同一のデータに関して、全開集合上の標準表示、周囲への一意延長とその Poisson 性、[周囲と超曲面の両方の一般階数](../NcCubic/NormalRank.lean) を要求する。分類の参照版の結論にこれらの階数が加わる。

### ブロックの内在的復元

[ne:blocks](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L558-L567) ／ [BlocksStatement](../NcCubic/PaperBlocks.lean#L297) ／ [blocks](../NcCubic/PaperBlocks.lean#L304)

`SchemeDescription` は縮約の外積平方の係数イデアルと混合積イデアルの等号、根基性と座標環の被約性を含む。非空の直和では極小素イデアルが各ブロックの双対空間を定める。`recovered` は $P$ だけから元の部分空間の集合を返す。基底や共通中心の三次式の各項への割り振りの一意性を意味しない。

この補題での「被約な和」は直前の正規形と同じくブロック数が正の場合に読む。空の直和にも拡張すると $W=0$ で、縮約方程式は零イデアルになり $D_P=\operatorname{Spec}\mathbb C$ を得る。空な部分空間族の和集合とは一致しないため、[空の添字の場合](../NcCubic/PaperBlocksSquare.lean) を別に定めている。[スキームと台の和の判定](../NcCubic/PaperBlocksCoordinates.lean) は、双方の表示と添字の非空性との同値、各成分の座標環から三変数多項式環への同型と全変数の像を与える。

### 階数2と一般三次超曲面

[cor:pg-generic](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L580-L584) ／ [GenericStatement](../NcCubic/PaperGeneric.lean#L20) ／ [generic](../NcCubic/PaperGeneric.lean#L49)

三次式を固定したときの非零構造では、Poisson 条件と一般階数2の連言が三重ベクトルの分解可能性と同値になる。被約なパラメータ空間はその錐の消滅イデアルと Grassmann 錐の素イデアルの等号、整な射影スキームと閉埋め込みで比較する。任意の拡大体での点による判定もある。後半は三次式の係数空間で稠密な主開集合の存在を要求し、その各点で滑らかさと全ての非零 Poisson 構造の一般階数2を得る。

## 中心、対数形式とシンプレクティック葉

正規形のブロック数を $K$ と書く。第一積分などで Lean の添字は $K=k+1$ を使う。一つも中心変数がないときは $N=3K\ge5$ より $K\ge2$ である。任意の基底を選ぶ際は、元の多項式の括弧がその基底で各ブロックの Jacobian 括弧の和に移ることを含めている。

### Poisson超曲面

[prop:pg-casimir](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L615-L620) ／ [CasimirStatement](../NcCubic/PaperCasimir.lean#L74) ／ [casimir](../NcCubic/PaperCasimir.lean#L84)

既約斉次式 $G$ の零スキームについて、[Stable](../NcCubic/PaperCasimirSheaf.lean) は射影空間上の全開集合でイデアル層を保存することを課す。これと錐上の中心性との同値には $G$ と三次式の互いに素性を仮定しない。`LinearConclusion` は一次中心の基底に加え、双対座標で活性座標を零とする閉埋め込み、核の同定、超平面との対応を含む。$m=0$ の場合もパラメータ空間が空であることを別に課している。

### 最高外積と対数形式

[prop:pg-log](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L643-L665) ／ [LogStatement](../NcCubic/PaperLog.lean#L15) ／ [log](../NcCubic/PaperLog.lean#L28)

[Display](../NcCubic/PaperLogDisplay.lean) は固定した体積の規約で非零定数を $K!$ に定め、最高外積を縮約する。Euler 方向を挿入した後、持上げの選択によらない商接空間上の交代形式と比較する。超曲面では最後の $df_K$ を除き、法線の $dF$ による評価を掛ける式と値1の法線の存在がある。[対数表示](../NcCubic/PaperLogFormula.lean) には分母の非零条件を置き、$m=0$ の係数3を残す。

[Realization](../NcCubic/PaperLogSections.lean) は適合基底での射影空間と三次超曲面そのものに対し、微分形式の外積と Serre の捻りのテンソル積の大域切断を使う。次数は $m+K-1$ と $m+K-2=n-2K$、捻りは $N$ と $N-3$ である。[係数の貼り合わせ](../NcCubic/PaperLogSectionsGlue.lean) から存在と指定した係数での一意性を得る。[非零性](../NcCubic/PaperLogSectionsNonzero.lean) には第一積分の微分の全射性を使う。$X$ 上で形式が0次になる場合にも通用する。

[切断の引き戻し](../NcCubic/PaperLogSectionsPullback.lean) は最後の三次式を除いた列から作る周囲の切断に適用する。各点の接ベクトルでの評価と [最高外積との比較](../NcCubic/PaperLogSectionsVolume.lean) に加え、周囲での両対数表示は [各因子が可逆な開集合](../NcCubic/PaperLogSectionsDLogAtlas.lean) 上で捻った形式の切断としても一致する。

### 重み付き射影空間への写像

補助課題 ／ [FibresStatement](../NcCubic/PaperFibres.lean#L118) ／ [fibres](../NcCubic/PaperFibres.lean#L129)

[FirstIntegrals](../NcCubic/PaperFibres.lean) は重み1の中心座標と重み3のブロック三次式を並べる。非定義点の条件、比座標での有理式、一般点での微分の全射性、核と Poisson 分布の等号を含む。$X$ 上での制限は $\sum_s f_s=0$ で最後の座標を消した写像となる。

補足の [重み付き Proj](../NcCubic/PaperFibresClosed.lean) の閉点はこの軌道商に対応する。[制限の可換性](../NcCubic/PaperFibresFactor.lean) を開部分スキームからの射で確かめ、[通常の射影空間への同型](../NcCubic/PaperFibresOrdinary.lean) は全ての重みが3のときに $\mathbb C$ 上で次数を付け直す。底の次元は射影空間で $m+K-1$、$X$ で $n-2K$。いずれもスキームの位相的 Krull 次元で検証した。

[元の埋め込みからの構成](../NcCubic/PaperFibresNormal.lean) は任意の非零切断から正規形と二つの優越的有理写像を同じ基底で実現する。中心変数がない場合には、[射影超平面への写像](../NcCubic/PaperFibresOrdinaryProjection.lean) と [複素数体上の可換性](../NcCubic/PaperFibresOrdinaryDiagram.lean) も照合した。超平面が一点の場合も含む。

### 第一積分と解析的な葉

[prop:pg-first-integrals](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L688-L697) ／ [IntegralsStatement](../NcCubic/PaperIntegrals.lean#L44) ／ [integrals](../NcCubic/PaperIntegrals.lean#L55)

`Leaves` は各ファイバーの最大階数部分を取り、その各連結成分を対象とする。位相は複素錐からの商位相である。[SymplecticLeaf と CubicLeaf](../NcCubic/PaperIntegralsLeaf.lean) には解析的な局所表示、接空間と分布の一致、二形式の非退化性、逆写像と外微分の消滅、局所表示の重なりでの一致がある。極大性では階数が一定で分布に接する連結な解析的はめ込みを比較する。重み3の値しか非零でない点でも局所座標がある。

[一般の値についての証明](../NcCubic/PaperFibresRational.lean) は両方のスキームの有理写像が優越的で、底の稠密開集合の各閉点に最大階数の葉が存在することを与える。各平面制限に滑らかさを課すのは閉包の主張からである。

### 一般の葉の閉包

[prop:pg-leaf-closure](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L711-L717) ／ [ClosureStatement](../NcCubic/PaperClosure.lean#L59) ／ [closure](../NcCubic/PaperClosure.lean#L70)

`SmoothPlanes` は各平面制限が非零で滑らかな曲線を定めることを課す。`General` は対象とする主開集合を通る各葉を量化し、周囲と $X$ のそれぞれで稠密開集合上の存在も課す。[Description](../NcCubic/PaperClosureFibre.lean) では $m>0$ なら $u=ct$ を代入し $3K+1$ 変数で $K$ 本、$m=0$ なら $3K$ 変数で $K-1$ 本の三次式を取る。[個々の葉の錐の消滅イデアル](../NcCubic/PaperClosureLinear.lean) を線形部分空間内と周囲で求め、[素性、正則列と次元](../NcCubic/PaperClosureDimension.lean) によって次元 $2K$ の整な完全交叉となることを表す。

### Fermat三様体の検算

[ex:pg-fermat-threefold-leaves-zeros](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L933-L968) ／ [ThreefoldStatement](../NcCubic/PaperThreefold.lean#L74) ／ [threefold](../NcCubic/PaperThreefold.lean#L84)

係数 $1/3$ の式、最初の三変数の三重ベクトル、対応する非零 Poisson 切断を指定している。中心座標二つが与える第一積分、$u_2=cu_1$ の葉の閉包の斉次イデアルと $1+c^3\ne0$ での滑らかさを確かめる。零スキームは二つのイデアル層の共通部分と台の非交性で比較し、平面曲線の滑らかさ、整性、種数1、基点を含む。残余の三つの点では [実際の茎の同型](../NcCubic/PaperThreefoldLength.lean) から各変数の二乗を零とする三変数の環と各長さ8、全長24を得る。[元の双ベクトルの零点スキーム](../NcCubic/PaperThreefoldOriginal.lean) への余積同型について、二つの埋め込みとの可換性および一意性を `ZeroData` の最後の二条件で検証した。

## 退化スキームと固定したスキームの成分

以下でも $k$ は三変数ブロックの数、$m$ は中心変数の数である。$A_s$ はブロックの偏微分、$p_s$ はその $x_s$ との内積である。仮定 `SmoothPlanes` は三次斉次性と、中心変数を零にして得た各平面三次曲線の非零性・滑らかさを含む。

### 退化イデアルの三種の生成元

[prop:pg-deg-ideal](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L784-L795) ／ [IdealStatement](../NcCubic/PaperIdeal.lean#L44) ／ [ideal](../NcCubic/PaperIdeal.lean#L54)

平面制限の滑らかさを仮定しない。任意の適合基底で、$j$ 個のブロックを選び偏微分を一つずつ掛ける。[生成元の定義](../NcCubic/DegeneracyPolynomials.lean) は、これに中心変数を掛ける場合、選んでいないブロックの変数を掛ける場合、選んだ一つの偏微分をそのブロックの $p_s$ に替える場合を区別する。いずれも次数 $2j+1$ である。

[イデアル層の判定](../NcCubic/DegeneracySheaf.lean) では各標準開集合の座標環の全商環で $j$ 乗の外積が消えることを調べる。従って冪零元を保ったまま、周囲のイデアル層と $F$ を加えたものの両方を一意に決める。原典の $1\le j\le k$ を含めて全ての自然数を許す。[ブロック分解からの構成](../NcCubic/PaperDegeneracyCanonical.lean) では、$n\ge3$ で体積元の和から実際の非零 Poisson 切断を作る。与えた基底での両イデアル層をこの切断と一意延長の構造層上の括弧で定義した退化スキームの閉像に同定する。

### 臨界被覆

[lem:pg-critical-cover](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L816-L834) ／ [CoverStatement](../NcCubic/PaperCover.lean#L113) ／ [cover](../NcCubic/PaperCover.lean#L118)

$m>0$ のときの `FiniteFlatProjection` は基点を持たない中心座標による有限平坦全射であり、各標準開集合での自由加群の階数は $K_s$ で $8$、$\Delta$ で $8^k$ となる。`IsLimit` は共通の底でのファイバー積の普遍性を表す。部分交叉 $\Gamma_I$ は二次式 $3|I|$ 本で切られ、$3|I|<N$ のとき、またそのときに限って非空である。次元は $N-1-3|I|$、次数は $8^{|I|}$ である。$m=0$ での $\Delta$ の空性を別に結論する。

次数は Hilbert 関数の高次での有限差分で測る。[双対化層](../NcCubic/PaperCoverAdjunction.lean) には射影完全交叉の標準的な表示を使う。斉次正則列の Koszul 分解を双対化して得る最上部の次数付き Ext の層を、同じ型の任意の表示について指定した捻りと同定する。$\Delta$ の捻りは $3k-m$ である。

### 全退化台と零点スキーム

[prop:pg-deg-support](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L865-L877) ／ [SupportStatement](../NcCubic/PaperSupport.lean#L68) ／ [support](../NcCubic/PaperSupport.lean#L78)

各 $0\le r<k$ で、台を $|I|=k-r$ の $\Gamma_I$ と $|L|=r+1$ の結合 $J_L$ の和集合として与える。この等号は全スキーム点について成立し、超曲面上では $X$ との交わりを取る。$r=0$ では、平面三次曲線と $\Delta$ または $Z$ のイデアル層の共通部分を求め、[余積への分解](../NcCubic/PaperSupportCoproduct.lean) が周囲の射影空間への閉埋め込みと可換であることも要求する。

[元の切断での比較](../NcCubic/PaperSupportOriginal.lean) は $n\ge3$ とし、任意の非零 Poisson 切断から表示と一意延長を得た後、この表示の平面制限の滑らかさを仮定して台の逆像と余積の同型を結論する。指定した表示が既にある場合は `DegeneracySupport.original` がその基底での結論を与える。元のスキームへの余積同型の一意性は各因子の埋め込みを指定している。

### 残余零点の完全交叉

[prop:pg-zero-ci](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L896-L905) ／ [ZeroCIStatement](../NcCubic/PaperZeroCI.lean#L41) ／ [zeroCI](../NcCubic/PaperZeroCI.lean#L49)

`ResidualZero.Data` は閉埋め込みの核を上記の $Z=\Delta\cap X$ と同定する。$m=1$ で空、$m\ge2$ で型 $(2^{3k},3)$、次元 $m-2$、次数 $3\cdot 8^k$、双対化層の捻り $3k+3-m$ を得る。滑らかで正次元の場合の既約性は $K_s,\Delta,Z$ のそれぞれについて独立に成り立つ。

`FixedGeneral` は $k\ge1$ で平面三次式を任意に固定し、全ての斉次持上げをパラメータ化する。同時に滑らかになる主開集合が、他の任意の非零多項式の非消滅域と交わることを含む。

### 全階数のBondal不等式

[thm:pg-bondal](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/bondal_cubic.tex#L15-L23) ／ [BondalStatement](../NcCubic/PaperBondal.lean#L58) ／ [bondal](../NcCubic/PaperBondal.lean#L73)

$n\ge3$ の任意の滑らかな射影三次超曲面の閉埋め込みと任意の Poisson 切断から始める。零切断の退化イデアルは全アフィン開集合で零となる。非零ならば `NormalDisplay` で選んだ同じ基底で一般階数 $2k$ と括弧の変換を求め、`Bounds` では $2j<n$ の場合に次元下界 $2j+1$ を、$j\ge k$ の場合に超曲面全体との等号を結論する。

$j<k$ ならば `Inside` は $j+1$ 個の平面曲線の結合の消滅イデアルを指定し、整性と次元 $2j+1$ に加え、退化スキームへの閉埋め込みと周囲の射影空間上での可換性を与える。平面制限が特異または零でも適用できる。

[括弧からの構成](../NcCubic/PaperBondalPower.lean) は任意の相対双ベクトルに対し、各アフィン開での交代積が一意なイデアル層を定めること、定数との括弧が零であれば多項式環の商で座標の組だけを使えることを示す。

[交代積による全商環での判定](../NcCubic/PaperBondalCriterion.lean) を使う。[Comparison](../NcCubic/PaperBondalComparison.lean) の第一の等式は $X$ の閉埋め込みによる像のイデアル層を $\mathcal I_X+\mathcal I_j(\pi)$ とする。残りの二つは適合基底への変換後に、延長と元の切断から作ったイデアル層をそれぞれ三種類の生成元、及びそこに $F$ を加えた表示と比較する。外積の指数は $j+1$ で、生成元の次数は $2(j+1)+1$ である。

[OriginalBounds](../NcCubic/PaperBondalTransport.lean) の閉埋め込みの終域は、元の超曲面で定義したイデアル層の閉部分スキームである。$j\ge k$ ならこのイデアル層は零である。最終型は全ての切断に対して次元の下界と [その下界を満たす既約成分の存在](../NcCubic/PaperBondalComponent.lean) を同時に結論する。射影結合自体が既約成分であるとは主張していない。

### 恒等的に零の平面制限

[prop:pg-zero-restriction](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/special_poisson_blocks.tex#L5-L8) ／ [ZeroBlockStatement](../NcCubic/PaperZeroBlock.lean#L223) ／ [zeroBlock](../NcCubic/PaperZeroBlock.lean#L238)

零となるブロックの添字を任意に指定して $m\ge3$ を導く。等号の例は九変数で $\sum_{i=1}^3 (u_i a_i^2+u_i^3+b_i^3)$ を取る。二つのブロック、第一ブロックの平面制限の消滅、射影的滑らかさ、対応する三重ベクトルの非零性と Jacobi 恒等式を含めた。

### Fermatの場合の厚化

[prop:pg-fermat-thickening](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/special_poisson_blocks.tex#L33-L39) ／ [ThickeningStatement](../NcCubic/PaperThickening.lean#L96) ／ [thickening](../NcCubic/PaperThickening.lean#L107)

係数 $1/3$ で正規化した Fermat 式のブロック偏微分が $x_{si}^2$ であることから、$\Delta$ の斉次イデアルを求める。$m>0$ では中心線形空間と、$m\ge2$ の $Z$ では中心の Fermat 超曲面と台が一致する。`HasTransverseCharts` は中心座標での被覆、変数の比を保つ座標環の同型とスキームの同型、係数環上の $8^k$ 個の基底を与える。任意の体への底変換で得る局所環の組成長が $8^k$ である。$m=0$ の空性も含む。

### 節点型と尖点型の五次元例

[ne:smooth](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/nonelliptic_poisson_components.tex#L31-L33) ／ [SmoothStatement](../NcCubic/PaperSmooth.lean#L160) ／ [smooth](../NcCubic/PaperSmooth.lean#L165)

節点型と尖点型の七変数三次式の両方について、全偏微分の共通零点と原点を同定する。非零性と三次斉次性も要求する。

### 線形化の階数33

[ne:rank](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/nonelliptic_poisson_components.tex#L75-L83) ／ [MinorStatement](../NcCubic/PaperMinor.lean#L77) ／ [minor](../NcCubic/PaperMinor.lean#L102)

三重ベクトルの標準基底、辞書式順序と線形化の行列を固定する。Jacobi の式を与える三階微分と、$P_0+tQ$ における $t$ の係数を同定している。列 $(012),(345)$ を除いた小行列で、節点型は $2^{24}3^{12}$、尖点型は $-2^{33}3^{12}$ を整数上で得る。除いた二列の消滅、整数と複素数上の階数 $33$、核の計算に加えて、三重ベクトルでの核と $L$ の等号がある。

### 非楕円型既約成分

[ne:main](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/nonelliptic_poisson_components.tex#L17-L28) ／ [NonellipticStatement](../NcCubic/PaperNonelliptic.lean#L20) ／ [nonelliptic](../NcCubic/PaperNonelliptic.lean#L68)

滑らかな五次元超曲面上の双ベクトルへの線形同型と標準代表を用いる。[幾何学的な括弧との比較](../NcCubic/PaperNonellipticBivectorComparison.lean) で固定スキームの定義イデアルを同定する。和の点で双対数の持上げを $L$ でパラメータ化し、そこを含む主開集合で平面への制限の同型と滑らかさを証明する。$L$ は極小素イデアルが定める被約成分で、二つの係数がともに非零である部分の閉包である。

この稠密な部分での一般 Poisson 階数は4で、任意のブロック表示が同じ二平面を射影的に与える。[局所方程式](../NcCubic/PaperNonellipticCurves.lean) は $yz+y^3+z^3$ と $z^2+y^3$ であり、二つの異なる接線と重接線を区別する。いずれの特異曲線も既約で、もう一方は滑らかな Fermat 曲線である。任意の適合基底で少なくとも一つの制限の勾配が原点以外でも消える。

## 分離型四様体、Hessian と持上げ

### 分離型と純楕円型

[prop:pg-split-elliptic](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L985-L1014) ／ [EllipticStatement](../NcCubic/PaperElliptic.lean#L17) ／ [elliptic](../NcCubic/PaperElliptic.lean#L22)

二つの平面三次式には、それぞれ滑らかな平面曲線を定めることを課す。`Construction` は適合する表示の存在と、各表示で両ブロックの Jacobian 括弧に対応する一般階数4の Poisson 切断を与える。[PurelyElliptic](../NcCubic/PaperEllipticGeometry.lean) は次を展開した条件である。

- Pfaffian のイデアル層と二曲線の結合のイデアル層が等しい。反標準性は次数3の有効 Cartier 因子と、超曲面の双対化層の捻り $-3$ による。後者は斉次座標環の Koszul 分解と段付き Ext で表す。
- 被約性、既約性、正規性と特異点の判定を含む。特異スキームの被約化は Poisson 零スキームに一致し、二曲線の非交和になる。さらに補足の [特異スキームの計算](../NcCubic/PaperSplitSingular.lean) は根基を取る前の環を明示し、横断長8を得る。
- [重複度](../NcCubic/PaperEllipticMultiplicity.lean) は両曲線の各点の局所環において、方程式がイデアルの三乗に属し、四乗には属さないことである。[modular 場](../NcCubic/PaperEllipticModular.lean) は剰余体で接空間の座標を取り、任意の局所体積形式の対数微分について発散の非零成分を計算する。

[AtEveryModel](../NcCubic/PaperEllipticOriginal.lean) では、適合基底で二式の和に移る任意の三次式と、それを定義イデアルの生成元とする任意の閉埋め込みを量化した。超曲面の滑らかさ、標準表示を指定した切断の一意性、一般階数4は結論である。[OriginalGeometry](../NcCubic/PaperEllipticOriginalData.lean) は全退化イデアルを元の切断から定め、閉像と引き戻しを比較する。階数2以下の因子は整な正規有効 Cartier 因子となり、曲線上の各素点で元の局所環での消失次数も3となる。

[特異性の判定](../NcCubic/PaperEllipticOriginalSection.lean) は標準開の逆像上の各素イデアルで、元の構造射による複素数体上の代数を使う。[modular 場の計算](../NcCubic/PaperEllipticOriginalModular.lean) は、零点の任意の体値点で四座標と双対な複素導分を取り、体積密度の対数微分の項を含む発散が非零になることを元の切断環で述べる。

### Hessian判定

[cor:pg-cubic-fourfold-elliptic](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L1099-L1117) ／ [HessianStatement](../NcCubic/PaperHessian.lean#L73) ／ [hessian](../NcCubic/PaperHessian.lean#L82)

三条件を隣り合う二つの同値で結ぶ。[ContainsPlane](../NcCubic/PaperHessianTensor.lean) は周囲の6次元ベクトル空間の3次元部分空間上で、全ての非零点の Hessian の階数を3以下とする。平面の点に $F=0$ を課していない。`EveryStructure` は一般階数4の各切断について、一つの基底と分離表示で `NormalDisplay` と `PurelyElliptic` の両方を満たす。平面から分離表示への方向は [三階微分を使う証明](../NcCubic/PaperHessianBasis.lean) で閉じた。

### 可約Hessianの反例

[ex:pg-reducible-hessian-no-rank-four](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L1141-L1195) ／ [ReducibleStatement](../NcCubic/PaperReducible.lean#L16) ／ [reducible](../NcCubic/PaperReducible.lean#L35)

例の末尾の四変数三次式と全式の滑らかさをそれぞれ検査する。Hessian の行列式の因子分解、末尾の因子の値 $-15$ に加え、射影零点空間で `PreirreducibleSpace` が成立しないことを含む。全ての Hessian に対する自己共役行列が $\operatorname{diag}(a,b,cI_4)$ の形に尽き、冪等元の階数は $0,1,2,4,5,6$ に尽きる。該当する全ての閉埋込みで一般階数4の Poisson 構造を排除する。[座標変換](../NcCubic/HessianChange.lean) でこの行列の集合は共役で移る。[射影子による判定](../NcCubic/HessianRankTest.lean) では、滑らかな三次四様体で一般階数4をもつことと階数3の自己共役な冪等元の存在を両方向に示した。

### 高次消失を保つ持上げ

[prop:pg-triple-lifting-obstruction](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L1205-L1228) ／ [LiftingStatement](../NcCubic/PaperLifting.lean#L62) ／ [lifting](../NcCubic/PaperLifting.lean#L67)

次数 $d$ の非零大域切断で定まる滑らかな超曲面、空でない滑らかな閉中心とその包含を仮定する。$q=r-1\ge1$ と置く。[positive_iff](../NcCubic/LiftingDimension.lean) は `Positive` と各連結成分の位相的 Krull 次元の正値性を同一視する。[from_homogeneous](../NcCubic/LiftingCanonical.lean) は斉次多項式と $r\ge2$ を直接入力に取る。

`Conclusion` は各標準開での消失条件を超曲面上の中心のイデアル層の冪への所属で照合する。制限の単射性と `Function.Exact`、障害が消えることと消失次数を保つ斉次式の一意存在の同値、連結な場合の全単射を含む。[一次コホモロジー](../NcCubic/LiftingQuotient.lean) は右導来関手で、構造層から厚みへの制限に伴う負の境界写像が成分定数の対角商からの同型を誘導する。障害写像は原典の局所補正の式で構成し、任意の大域持上げと局所補正について同じ式を満たすことと、その条件による一意性を示す。

### 二成分の非零障害

[cor:pg-split-lifting-obstruction](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_geometry.tex#L1298-L1308) ／ [ObstructionStatement](../NcCubic/PaperObstruction.lean#L65) ／ [obstruction](../NcCubic/PaperObstruction.lean#L76)

二組の座標の任意の番号付けを許し、$\mathbb P^5$ 上で二曲線の余積と中心の同型を取る。$g$ の制限の三重消失を示し、上記と同じ障害写像を適用する。二曲線の順序を固定した対角商への同型で $(0,1)$ の類を得る。非零性と持上げ不存在を別々に結論する。

[一次コホモロジーでの値](../NcCubic/PaperSplitLiftCohomology.lean) は第2成分から第1成分を引く規約で1となる。[全ての三次持上げ](../NcCubic/PaperSplitLiftPencil.lean) は $g+\lambda F$ であり、二つの三重消失条件は順に $\lambda=0$ と $\lambda=-1$ である。文献の版や著者の意図に関する判断は形式化の対象に含めていない。

## 固定商と相対商

原典ではスカラー倍を同一視せず、零の双ベクトルを含める。$N=n+2$ で、ここでは $n\ge3$ を通して仮定する。[相対族の定義から定理まで](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_moduli_stacks.tex#L77-L152) を併せて読んだ。

### 族におけるJacobi方程式

補助課題 ／ [FamilyStatement](../NcCubic/PaperFamily.lean#L20) ／ [family](../NcCubic/PaperFamily.lean#L31)

`Equation` は斉次三次式と勾配の滑らかさを持つ。複素数上での孤立零点条件との同値は [PaperFamilySmooth](../NcCubic/PaperFamilySmooth.lean) にある。[SchemeLaw](../NcCubic/PaperFamilySchemeLaw.lean) は射影係数空間の滑らかな開集合を用い、各係数を規格化するチャートで閉埋込みと定義イデアルを特定する。

`SectionLaw` はアフィン基底上で $P\otimes F$ を勾配による縮約に送り、全ての交代二重導分を得る。超曲面の標準開集合の座標環で貼り合わせと括弧を計算する。$F$ を $uF$ としたとき $P$ を $u^{-1}P$ とする重なりの公式と、Jacobi イデアルが二次式で有限生成されることも含む。[BaseChangeLaw](../NcCubic/PaperFamilyAffineLaw.lean) の試験環には被約性を仮定しない。局所的な行列の持上げと中心の自明な作用を [ActionLaw](../NcCubic/PaperFamilyActionLaw.lean) で調べ、相対商には実際の射影線形群の作用亜群を用いる。

### 固定商スタック

[prop:pg-fixed-stack-algebraic](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_moduli_stacks.tex#L33-L41) ／ [FixedStatement](../NcCubic/PaperFixedStatement.lean#L15) ／ [fixed](../NcCubic/PaperFixed.lean#L12)

[F を固定したスキーム](../NcCubic/PaperFixedScheme.lean) は普遍 Jacobi イデアルによる商環のスペクトルである。[自己 Schouten 括弧のイデアルとの等号](../NcCubic/PaperFamilyJacobiScheme.lean) により、冪零元も保持する。[GeometricAction](../NcCubic/PaperFixedPoints.lean) は、任意の複素スキームへの基底変更後の全自己同型の群値関手を有限エタールな群スキームで表す。その表現が与える作用と正則な括弧の押し出しの同値を、全ての試験対象で要求する。

商は [fppf スタック化](../NcCubic/StackQuotientActual.lean) である。[FiniteTypeDM](../NcCubic/StackQuotientFiniteModel.lean) には商自体の DM 性、同じサイト上の小さい代数的モデルの存在、全てのそのようなモデルでの構造射の有限型性が入る。適合するサイトの存在も別に要求する。既約成分の全単射は原典と逆向きに書き、固定スキームの各成分 $Z$ の軌道をアトラスによる $Z$ の像に送ることを明記する。証明中の [アトラスの有限エタール全射性](../NcCubic/PaperFixedAtlas.lean) と [像の逆像](../NcCubic/PaperFixedImages.lean) は別の補題である。

最後に [04TK の適用](../NcCubic/StackQuotientAlgebraic.lean) では、始域射の滑らかさから商の代数性と同じサイト上のモデルをともに得る。固定商の場合は有限エタールな始域射の滑らかさを用いる。

### 相対商スタック

[thm:pg-relative-stack-algebraic](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/poisson_moduli_stacks.tex#L142-L152) ／ [RelativeStatement](../NcCubic/PaperRelativeStatement.lean#L20) ／ [relative](../NcCubic/PaperRelative.lean#L13)

`Supports` は対と三次式のそれぞれについて射影線形群の作用亜群を収めるサイトの条件で、代数性を仮定しない。両者で有限型 DM 性を要求する。[Forgetful](../NcCubic/PaperRelativeForget.lean) はスタック化上の表現可能性、アフィン性、局所有限型性に加え、任意の二つの代数的モデル間でアフィン性と有限型性を要求する。[自己同型の写像](../NcCubic/PolarRelativePGLCanonical.lean) は対の安定化群から三次式の安定化群への閉はめ込みに一致する。

[二つの引戻し](../NcCubic/PaperRelativeFibres.lean) は同じ忘却射についての 2-ファイバー積である。[任意の複素点](../NcCubic/PolarRelativePGLArbitrary.lean) について三次式による表示を取り、指定した点自身への引戻しで固定スキームを得る。[残余 gerbe](../NcCubic/PolarRelativePGLResidualFibres.lean) は Stacks 06MT の述語と 06MU の包含を用い、引戻しが固定商になる。全ての固定ファイバーを同時に扱う `Sites` と `Supports` が成り立つ共通サイトの存在が含まれる。

[忠実性からの表現可能性](../NcCubic/PaperAutStackFaithful.lean) は代数的モデルで 04Y5 を適用してスタック化上に戻す。[モデルを仮定する補題](../NcCubic/PaperRelativeModels.lean) の二つの前提に 04TK とこの結果を使う。[自己同型の像](../NcCubic/PolarRelativePointInertia.lean) は Poisson 構造を保つ部分群である。[複素点の間の矢](../NcCubic/PaperRelativeArrows.lean) は表示を取れば異なる三次式の間でも幾何学的な Poisson 同型と全単射になり、合成と逆射を保つ。

原典の定義には、対を同型で分類するとの説明がある。[GeometricAction](../NcCubic/PaperRelativePGLChangeGeometry.lean) の座標変換による押し出しを、[LocalLinearization](../NcCubic/PaperRelativeLinear.lean) で任意の同型と照合した。二式の係数はともに動いてよく、三次式と勾配の条件だけを課す。[Induces](../NcCubic/PolarMovingBase.lean) は行列が誘導する射と与えられたスキーム同型の等号である。基底上の有限主開被覆の存在と [中心の不定性](../NcCubic/PolarSpreadFaithful.lean) が結論となる。局所環では [対の矢の実現](../NcCubic/PolarMovingGraph.lean) の全単射が含まれる。定義域の二つの代表に Jacobi を課さないので、Jacobi 零スキーム上の対も含む。一般の基底で大域的な行列の存在を要求していない。

さらに補足として、任意の複素代数上で [射影線形群の矢と対の同型の全単射](../NcCubic/PolarSpreadGlobal.lean) を確認した。射影座標には群スキームの点を使う。底変換・合成・逆射と整合し、[Jacobi イデアル](../NcCubic/PolarMovingPoisson.lean) も保たれる。相対商の小さいモデルでは任意の対象が [アフィンな fppf 被覆上で代表を持つ](../NcCubic/PaperRelativeLocalFrames.lean)。サイトのアフィンな対象上で二つの代表を選ぶと、[三次式の商の矢](../NcCubic/PaperRelativeSiteCubics.lean) は基底上の同型に、[対の商の矢](../NcCubic/PaperRelativeSitePairs.lean) は括弧を保つ同型に対応する。[忘却との整合性](../NcCubic/PaperRelativeSiteForget.lean) は同じ忘却関手をモデル間に移し、両端で決まる比較同型により移送した矢について述べている。

## Fermat 型と相対モジュライの成分

原典の第1項から第3項までを合わせて一件として数える。三つとも既約成分は基礎位相空間で取り、零構造を除いた場合も比較する。

### 次元式の算術

補助課題 ／ [NumbersStatement](../NcCubic/Classical.lean#L1377) ／ [numbers](../NcCubic/Classical.lean#L1390)

$N=3k+m$ として、各部分の Grassmann 錐の次元の和、許された三次単項式の数、相対商の次元式と隣接差、$k\ge2$ での余次元下界の正値性を扱う。スキームや商の幾何学的次元は次の各項で別に照合する。

### 第1項 固定Fermatスキーム

[thm:pg-fermat-relative-count](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/fermat_relative_poisson_components.tex#L20-L50) ／ [FermatSchemeStatement](../NcCubic/PaperFermatScheme.lean#L19) ／ [fermatScheme](../NcCubic/PaperFermatScheme.lean#L65)

$F_N=\sum_i z_i^3$ とし、滑らかさと次元、外積表示、零点イデアル、複素点を明記する。`Partition` は座標添字の各部分が三元以上の非順序集合分割である。各成分への全単射、定義イデアルの根基の交叉表示、極小素イデアルの集合を比較した。被約成分が対応する Grassmann 錐の積であることは、試験代数について自然な点の全単射で表す。次元は $3N-8k$。主開集合の複素点が稠密で、そこで一般階数が $2k$ となる。零を除いた部分への制限写像と分割数の和を含む。

### 第2項 固定Fermat商

[thm:pg-fermat-relative-count](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/fermat_relative_poisson_components.tex#L20-L50) ／ [FermatStackStatement](../NcCubic/PaperFermatStack.lean#L18) ／ [fermatStack](../NcCubic/PaperFermatStack.lean#L43)

有限エタールな自己同型群の射影対角部分と置換の半直積を取り、成分が同じ軌道に属することと、各部分の大きさの多重集合が一致することを同値にする。`Shapes` は各部分が三以上の整数分割である。群作用の商スタックの点空間に対して、全単射が各成分をアトラスの像に送ること、零を除いた開集合に制限できること、[母関数](../NcCubic/PaperFermatStackGenerating.lean) $\prod_{b\ge3}(1-q^b)^{-1}$ の $q^N$ の係数と成分数の一致を含む。

### 第3項 相対成分

[thm:pg-fermat-relative-count](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/fermat_relative_poisson_components.tex#L20-L50) ／ [RelativeCountStatement](../NcCubic/PaperRelativeCountStatement.lean#L56) ／ [relativeCount](../NcCubic/PaperRelativeCount.lean#L13)

`Index N` は $\lfloor N/3\rfloor$ 要素の有限型で、最初の添字が $k=1$ を表す。[Ranks](../NcCubic/PaperStackRelativeRanks.lean) は、相対商の層への所属を、実際の超曲面の非零切断が Jacobi を満たし一般階数 $2k$ を持つことと同値にする。各層は局所閉かつ既約で、自らの閉包で開稠密となる。閉包間の包含は添字が等しいときに限り、全ての成分を尽くす。零を除く制限の全単射とその前後での成分数を含む。

[Dimensions](../NcCubic/PaperStackRelativeStratumDimension.lean) は層と閉包の Krull 次元の両方を求める。$m=N-3k$ として、原典の

$$ k(3N-8)+\binom{m+2}{3}+k\left(10+6m+3\binom{m+1}{2}\right)-N^2 $$

との等号を整数で与える。射影線形群の商と代表を選んだ表示の [被約な層](../NcCubic/PaperRelativePGLReducedQuotients.lean) は同値で、それぞれの点空間の埋込みと像も明記する。次元と成分の結論の対象は射影線形群の商である。切片を仮定する補題から [実際の証明](../NcCubic/PaperRelativeCount.lean) では切片を構成して仮定を除いた。

[二つの表示での被約な局所閉部分スタック](../NcCubic/PaperRelativeReduced.lean)、[表の全8行](../NcCubic/PaperFermatTable.lean)、[一般三次での既約性](../NcCubic/PaperFixedGeneric.lean)、[固定商の成分を相対階数層に対応させる写像](../NcCubic/PaperFermatFibre.lean) は、この定理の三つの型とは区別した補足である。

## 付録の存在定理

### 低いtwistでの消滅

[lem:ci-low-twist-vanishing](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/complete_intersections.tex#L10-L18) ／ [VanishingStatement](../NcCubic/PaperVanishing.lean#L16) ／ [vanishing](../NcCubic/PaperVanishing.lean#L22)

[Variety](../NcCubic/PaperVanishingVariety.lean) は $\mathbb P^r$ の斉次イデアル、その[正の次数の斉次正則列による表示](../NcCubic/PaperCoverDegree.lean)、次数列の長さと $n$ の和が $r$ となること、構造射の滑らかさをデータとする。$n\ge2,\ 1\le p<n$、整数 $t\le p$ の全範囲を含む。結論は相対微分層の $p$ 次外冪と捻り層とのテンソル積の大域切断が一つずつ零になるという等号である。

### 完全交叉の存在判定

[thm:ci-poisson-existence](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/complete_intersections.tex#L92-L106) ／ [CIStatement](../NcCubic/PaperCI.lean#L28) ／ [cI](../NcCubic/PaperCI.lean#L35)

同じ完全交叉で、$n\ge3$、各方程式の次数が2以上と仮定する。接層の外積二乗の非零大域切断の存在、全ての開集合で Jacobi を満たすそのような切断の存在、次数列が空列・$(2)$・$(3)$・$(2,2)$ のいずれかであることの三者を `List.TFAE` で結ぶ。空列に長さの正値条件はなく、射影空間が含まれる。十分性には共通の行列式による構成を使う。

### 正規トーリック多様体

[prop:toric-poisson](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/complete_intersections.tex#L163-L167) ／ [ToricStatement](../NcCubic/PaperToric.lean#L16) ／ [toric](../NcCubic/PaperToric.lean#L21)

[トーラスのデータ](../NcCubic/PaperToricData.lean) は全複素代数上で自然な作用と稠密なアフィン開集合のトーラスとの同変な同一視である。正規トーリック多様体はこの条件を満たす。実際の証明に必要な仮定は整性、局所有限型、この作用と次元が2以上であることまでである。

[HasPoisson](../NcCubic/PaperToricPoisson.lean) は構造層上の相対的な Poisson 括弧、ある開集合上での非零な値、非零正則双ベクトル、Jacobi 恒等式、その双ベクトルから得る括弧との一致をすべて要求する。滑らかな場合の結論も含む。

### 射影斉次多様体

[thm:homogeneous-poisson](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/support/papers/sections/complete_intersections.tex#L180-L183) ／ [HomogeneousStatement](../NcCubic/PaperHomogeneous.lean#L49) ／ [homogeneous](../NcCubic/PaperHomogeneous.lean#L54)

滑らか、連結、射影的、次元2以上の条件に加えて、斉次性には [GroupHomogeneous](../NcCubic/PaperHomogeneousGroup.lean) を使う。これは有限型の代数群が複素数体上の作用射をもち、複素点に推移的に作用するという意味である。群のアフィン性や半単純性は仮定しない。軌道写像の微分からベクトル場を得て、結論は `Toric` と同じ `HasPoisson` である。
