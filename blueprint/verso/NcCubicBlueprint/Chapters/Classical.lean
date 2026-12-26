import Verso
import VersoManual
import VersoBlueprint
import NcCubic.Classical

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "古典論文の全定理" =>
%%%
tag := "classical"
file := "classical"
htmlSplit := .never
%%%

A-v66 の本文と付録の目標を原稿ラベルで記す。例は具体的な計算も含む。
三次超曲面では複素数体上で N が5以上、n は N−2、X は滑らかとする。
正規形では N は 3k＋m、各ブロックが同じ m 個の中心変数を共有する。
平面制限は中心変数を全て零とした三次式を指す。付録や一般の補題の仮定は各項目に従う。
証明欄のない項目は未完了であり、依存辺は採用予定の証明経路を含む。

# 正規形と復元
%%%
tag := "classical-1"
%%%

:::lemma_ "Gradient" (uses := "P2") (lean := "NcCubic.Paper.gradient")
`lem:pg-gradient`　勾配の正則列。滑らかさから全多項式環での正則列、正次数Koszul完全性と定数・一次の関係の消滅を示す。
:::

:::proof "Gradient"
原点でのパラメータ系の正則性を各初期部分列に用いる。その生成イデアルは斉次であり、
局所化の分母の定数項は非零なので、斉次成分ごとに元の環へ戻せる。
正次数の Koszul 完全性と低次数関係の消滅も滑らかさから同時に得る。
:::

:::lemma_ "Euler" (uses := "G0") (lean := "NcCubic.Paper.euler")
`lem:pg-euler`　射影Euler商。射影空間の接層外積二乗の−3 twistでH⁰とH¹を消し、二次係数表示をEulerと一次場の外積で割った商を同定する。
:::

:::proof "Euler"
Euler 列を外積二乗まで用い、−3 twist で両群の消滅を得る。二次係数と外積二乗のテンソル積から射影化を構成し、比座標で核を計算する。核は Euler ベクトル場と一次の場との外積の像である。全射性と合わせて商との線形同型を得る。全開集合で括弧の一致も確かめる。
:::

:::proposition "Represent" (uses := "G0, G2") (lean := "NcCubic.Paper.represent")
`prop:pg-represent`　任意の切断と一意な延長。F固定で外積三乗から全双ベクトル切断への線形同型を縮約式で与え、射影空間への延長の存在と一意性を同時に示す。
:::

:::proof "Represent"
G0 と G2 で構成した外積三乗から大域双ベクトルへの線形同型を使う。各元について全開集合の正則関数の括弧が三次式の微分による縮約から降下した括弧に一致する。閉埋込による余接写像の外積と引戻しの随伴で延長を定義し、三次超曲面への制限写像の同型性から延長の存在と一意性を得る。零切断も含む。
:::

:::proposition "Jacobi" (uses := "Represent, G1, Euler") (lean := "NcCubic.Paper.jacobi")
`prop:pg-jacobi-extension`　JacobiとSchouten括弧。X上のPoisson条件と錐の自己Schouten括弧の消滅を同値にし、射影空間への一意延長もPoissonであると結論する。
:::

:::proof "Jacobi"
Schouten 自己括弧を全開集合で評価し、錐の多項式の場合には各係数でも計算する。自己括弧は Jacobiator の2倍なので、標準表示での Jacobi の同値を適用できる。唯一の延長の二次係数を射影化し、法線方向の消滅から得られる標準表示の一意性を使うと、延長の括弧は錐の縮約を射影化したものに一致する。ゆえに延長も Poisson である。
:::

:::lemma_ "Linearize" (uses := "P3, P4") (lean := "NcCubic.Paper.linearize")
`lem:pg-linearize`　Hessianによる線形化。錐のJacobiと全点のHessianがK(P)に属する条件の同値、滑らかさから線形系の基点自由性を示す。
:::

:::proof "Linearize"
滑らかさから勾配の孤立零点条件を得る。Jacobiator を勾配で展開し、一次関係の消滅を使って
係数を四変数恒等式と照合する。さらに三次微分の対称性から、Jacobi の成否にかかわらず
Hessian の線形系には射影的な基点がない。
:::

:::lemma_ "Pencil" (uses := "L0") (lean := "NcCubic.Paper.pencil")
`lem:pg-nondegenerate-pencil`　非退化な形式の選択。任意の有限次元複素空間上の基点自由な対称形式の線形系に非退化形式が存在する。零次元も含む。
:::

:::proof "Pencil"
最大階数の形式の根基に非零ベクトルがあれば、補空間とそのベクトルの張る部分空間に制限する。
行列式の一次係数は補空間上の行列式と摂動の二次形式の値の積であり、基点自由性に反する。
零空間の場合も同じ命題に含む。
:::

:::lemma_ "Lie" (uses := "L4") (lean := "NcCubic.Paper.lie")
`lem:pg-basepoint-free-lie`　完全かつ中心零のLie代数。基点自由で原稿の四変数恒等式を満たす対称形式族から、sl₂の直和とのLie同型を与える。零代数も含む。
:::

:::proof "Lie"
可解根基と高階数因子を四変数恒等式で排除する。各単純因子の根に付随する三元から、
トレース零の二次正方行列の Lie 代数との同型を構成する。相異なるイデアルが可換なので
これらを直和上の Lie 同型にまとめられる。
:::

:::lemma_ "Quadratic" (uses := "L5") (lean := "NcCubic.Paper.quadratic")
`lem:pg-quadratic-lie`　三重ベクトルの分解。K(P)の基点自由性のみから独立な三次元空間とその非零体積元の和を復元する。Pが零なら空和。
:::

:::proof "Quadratic"
支持上で得た基底をブロック別に制限する。各基底の三重外積は非零で、
その包含写像による像の和が元の外積三乗の元に等しい。零テンソルと空和は互いに対応する。
:::

:::lemma_ "ProjectiveRank" (lean := "NcCubic.Paper.projectiveRank")
`lem:pg-projective-rank`　直線商での階数。有限次元空間上の双ベクトルを交代なsharp写像で表す。商写像と双対写像で挟んだ像の階数は、直線が元の像に含まれる場合だけ2落ちる。
:::

:::proof "ProjectiveRank"
交代性により、像と直線の共通部分は定義域を直線の零化空間に制限しても変わらない。
双対写像との階数比較と像上の次元公式を併用する。
:::

:::lemma_ "BlockRank" (uses := "T, ProjectiveRank") (lean := "NcCubic.Paper.blockRank")
補助課題　ブロックごとの像とEuler方向。各点で錐の階数が勾配非零ブロック数の2倍となることと、Euler方向が像に入る判定を示す。Xの稠密開集合での非消滅をmが零の場合も示す。
:::

:::proof "BlockRank"
ブロック勾配と共変ベクトルのベクトル積を用いる。勾配が非零なら三重積の式から像はその核平面で、
零なら像は零である。各ブロックから一つずつ偏微分を取った積に、中心変数があればその一つ、
なければ一つのブロック三次式を掛ける。三次式の素元性によって得られる共通稠密開集合では
Euler 方向は像に入らない。接超平面の包含とその双対による押し出しは階数を保つ。
:::

:::theorem "Normal" (uses := "T, BlockRank, Jacobi") (lean := "NcCubic.Paper.normal")
`thm:pg-normal`　一般階数を含む正規形。滑らかなXで非零切断の正規形と逆、共通中心変数、三つの巡回括弧と交差項の消滅、錐・射影空間・Xでの一般階数2kを同じ表示で示す。
:::

:::proof "Normal"
分類定理で得る各ブロックの体積元から三重ベクトルを復元する。同じ基底で三つの巡回括弧、交差項の消滅と共通中心変数を計算する。射影空間への一意な延長の括弧を全開集合上で縮約の射影化と同定する。錐での階数計算と比座標での微分の比較から、その延長と与えられた切断の一般階数がともに 2k となる。逆向きは任意の基底と三次式のブロック分解から同じ公式と階数を持つ非零切断を構成する。
:::

:::lemma_ "Blocks" (uses := "P0") (lean := "NcCubic.Paper.blocks")
`ne:blocks`　ブロックの内在的復元。Wの双対で縮約の外積平方の零スキームが各三次元双対ブロックの被約な和であることを示し、元の部分空間を順序を除き復元する。
:::

:::proof "Blocks"
縮約の外積平方を任意の四共変ベクトルで評価する。異なるブロックの二座標の積は、
非零の定数倍を除いて巡回座標での評価から得られる。逆に各平面への制限で外積平方が消える。
生成イデアルは座標平面の素イデアルの交叉に等しい。非零点と和をとっても零集合に残る点から
同じ成分を特定し、他の成分の零化空間をとると元のブロックを回収する。
:::

:::lemma_ "Numbers" (lean := "NcCubic.Paper.numbers")
補助課題　次元式の算術。各部分が3以上の分割で錐次元の和は3N−8k。許容単項式数の式、商次元の整理、隣接差3(3k−1)(N−3k)＋8、許容範囲での狭義減少とkが2以上での余次元下界の正値性。幾何的同定は別課題。
:::

:::proof "Numbers"
分割について帰納する。二項係数の分母を払い、次のブロックを加えるときに中心変数が3減ることを用いる。
:::

:::proposition "Generic" (uses := "Normal, Numbers")
`cor:pg-generic`　階数2と一般三次超曲面。固定X上の一般階数2の被約な射影パラメータ空間をGr(3,V)と同定し、一般の滑らかなXでは非零構造が全て一般階数2であることを示す。
:::

# 第一積分と葉
%%%
tag := "classical-2"
%%%

:::proposition "Casimir" (uses := "P2, G2") (lean := "NcCubic.Paper.casimir")
`prop:pg-casimir`　Poisson超曲面。既約斉次式による射影Poisson超曲面と錐上のCasimir条件の同値、一次中心の基底と超平面のパラメータ空間を示す。mが零なら空。
:::

:::proof "Casimir"
射影のイデアル層の安定性から Euler と Hamilton ベクトルの外積の可除性を得る。三次式の微分で縮約し、因子の重複度を用いて各成分を既約式で割り、一次の勾配関係を消去する。逆は局所化と貼合せによる。一次中心はブロックの体積元との縮約の核で、受動座標の張る空間に一致する。射影化を次数付き全射の核で記述し、中心座標がない場合の空性を含める。正規形の存在や一般階数を使わず、指定した体積元の和に直接適用できる。
:::

:::proposition "Log" (uses := "Normal") (lean := "NcCubic.Paper.log")
`prop:pg-log`　最高外積と対数形式。射影空間ではduと全dfの外積をEulerで縮約し、mが零と正の場合の対数表示を係数3も含めて示す。Xでは最後のdfを除きtwistはN−3となる。
:::

:::proof "Log"
活性ブロックの体積元を固定し、外積の最高冪を体積形式で縮約する。混合項を含む勾配を使っても、中心変数の微分との外積で不要な項は消え、係数は階乗となる。Euler 方向を入れて接空間の商へ降ろし、標準チャートの多項式表示と重なり上の微分による遷移式で捻りを確認する。中心があればその最初の座標、なければ最初の三次式を分母とし、後者では Euler 微分の係数3が残る。超曲面では最後の微分を三次式全体の微分に置き換えて法線を分離する。
:::

:::lemma_ "Fibres" (uses := "Log") (lean := "NcCubic.Paper.fibres")
補助課題　重み付き射影空間への写像。重み1のuと重み3のfによる有理写像、一般点での独立性と分布の核の同定を示す。Xでは総和零を課し、底の次元はn−2kとなる。
:::

:::proof "Fibres"
重み 1 の中心座標と重み 3 の各三次式を同時にとる。重み付き射影空間を非零組のスカラー作用の軌道で表し、分母を一つ固定してアフィン座標とその複素微分を計算する。勾配が全て非零の開集合の稠密性を示し、微分の全射性とその核が Poisson 写像の像であることを示す。超曲面では和が零となるので最後の三次式を消去でき、底の次元は n − 2k となる。
:::

:::proposition "Integrals" (uses := "Fibres")
`prop:pg-first-integrals`　第一積分と解析的な葉。双方で一般ファイバーの滑らかな最大階数部分の連結成分が極大な複素解析的symplectic leafであることまで示す。Xの底はm正で重み1がm個と3がk−1個、m零で次元k−2の射影空間。
:::

:::proposition "Closure" (uses := "Integrals")
`prop:pg-leaf-closure`　一般の葉の閉包。全平面制限が滑らかなら周囲とXの双方で一般葉の閉包は次元2kの既約完全交叉。m正で次元3kの射影空間内の三次k本、m零で次元3k−1の射影空間内の三次k−1本。
:::

# 退化スキームとBondal予想
%%%
tag := "classical-3"
%%%

:::proposition "Ideal" (uses := "T") (lean := "NcCubic.Paper.ideal")
`prop:pg-deg-ideal`　退化イデアルの三種の生成元。平面制限の仮定を置かず、1からkの各jでEulerと錐の第j外積から次数2j＋1の全生成元を得る。中心・選択内・選択外の三種のイデアル層の等号を示し、XでFを加える。
:::

:::proof "Ideal"
任意の可換複素代数上で Euler ベクトルと双ベクトルの外積を一ブロックずつ分け、縮約から三種の積の消滅を復元する。逆向きは同じ展開に従う。各斉次式は次数 2j＋1 をもつ。比座標の微分で写した双ベクトルは射影括弧の式を与える。勾配イデアルの根基を使って法線を選ぶと、接加群の外積への制限は一意である。各標準開集合の全商環でその零条件を判定し、斉次イデアル層の局所表示と比較する。超曲面にはその方程式を加える。平面制限には条件を課さない。
:::

:::theorem "Bondal" (uses := "Normal, Ideal") (lean := "NcCubic.Paper.bondal")
`thm:pg-bondal`　全階数のBondal不等式。零構造を含め0≤2j＜nで退化軌跡の次元は2j＋1以上。非零かつj＜kなら同次元の既約joinを含む。平面制限が零でも成り立つ。
:::

:::proof "Bondal"
零切断では任意のアフィン開上で括弧の交代積が消え、零イデアル層の閉埋込みは同型となる。非零なら正規形をとる。各平面制限から斉次な素因子を一つ、零なら直線を選ぶ。j < k のとき選んだ j + 1 個の曲線錐の積を射影化すると、独立な変数と素イデアルの高さにより整かつ次元 2j + 1 となる。三次式と退化イデアルの全生成元がこの積で消えるため、射影結合は退化部分スキームに閉埋込みをもつ。j ≥ k では添字集合の大きさから外積の式は全て消え、三次超曲面全体になる。
:::

:::lemma_ "Cover" (uses := "T") (lean := "NcCubic.Paper.cover")
`lem:pg-critical-cover`　臨界被覆。全平面制限が滑らかなら、m正で各臨界被覆とそのファイバー積の有限平坦性と次数8、8^kを示す。全ての部分臨界交叉の型・次元・次数と全交叉の双対化層を求め、m零では全交叉は空。
:::

:::proof "Cover"
中心座標が全て零なら活性座標も零となる。特殊ファイバーで三つずつの二次式が正則列をなすので、Hilbert 関数から得る斉次基底を持ち上げ、パラメータ環上の自由加群を得る。各中心チャートで次数零局所化の基底を作り、有限平坦射を構成する。局所的な積の普遍性を貼り合わせてスキームのファイバー積を得る。部分交叉でも同じ方法を使い、非空条件、Krull 次元と Hilbert 関数の差分による次数を計算する。Koszul 分解の最上段を双対化して得る次数付き Ext の層化は次数の総和から変数の個数を引いただけ捻った構造層である。中心が空なら全交叉も空である。
:::

:::proposition "Support" (uses := "Cover, Ideal") (lean := "NcCubic.Paper.support")
`prop:pg-deg-support`　全退化台と零点スキーム。滑らかな平面制限の下で階数2r以下の台をk−r個の臨界条件またはr＋1個のjoinの和と同定する。零点では楕円曲線群と臨界交叉の非交和をスキームとして示し、Xにも制限する。
:::

:::proof "Support"
各斉次素点の剰余体で退化イデアルを調べる。勾配積の消滅と平面制限の滑らかさから、臨界条件と射影結合の和を得る。零点では任意の標準チャートの商環で生成元を比較し、臨界交叉と各平面曲線のイデアル層の共通部分を得る。これらが互いに交わらないことを使い、周囲空間上の余積同型を作る。三次式を加えたイデアル層にも同じ結論を示す。
:::

:::proposition "ZeroCI" (uses := "Cover")
`prop:pg-zero-ci`　残余零点の完全交叉。平面制限を滑らかとする。mが1なら空、2以上なら二次3k本と三次1本、次元m−2、次数3·8^k、双対化層の捻り3k＋3−m。固定制限下の一般平滑性と正次元滑らかな場合の既約性を各対象で示す。
:::

:::proposition "ZeroBlock" (uses := "T") (lean := "NcCubic.Paper.zeroBlock")
`prop:pg-zero-restriction`　恒等的に零の平面制限。滑らかなXで一つの平面制限が零なら中心変数は少なくとも3個。ちょうど3個の滑らかな具体例を構成する。
:::

:::proof "ZeroBlock"
選んだ座標平面上でブロック方向の微分はすべて消える。残る中心方向の二次式の共通零点が原点のみなので、イデアルの高さから三本以上が必要になる。二ブロックと三中心変数で各座標ごとに混合項と二つの三乗を足した例を取り、全微分の零点、射影的滑らかさ、非零テンソルと Jacobi を直接確認する。
:::

:::proposition "Thickening" (uses := "T") (lean := "NcCubic.Paper.thickening")
`prop:pg-fermat-thickening`　Fermatの場合の厚化。m正の臨界交叉は各ブロック変数の平方で定義される中心の横断長8^kの厚化。mが2以上でX上も同じ厚みを持ち、m零で臨界交叉は空。
:::

:::proof "Thickening"
偏微分をブロック変数の平方と同定し、次数付き商の Proj が中心変数のチャートで覆われることを示す。各次数零局所化を中心の切片上の平方零変数の代数と同一視し、各比座標を追跡する。平方因子のない単項式が自由基底で、任意の体への基底変更後も局所環の組成長が所定の値になる。中心変数がない場合、被覆は空である。
:::

:::proposition "Threefold" (uses := "Closure, Support, Thickening")
`ex:pg-fermat-threefold-leaves-zeros`　Fermat三様体の検算。kが1でmが2の第一積分と一般葉の三次曲面を求め、零点の楕円曲線と三つの局所環を同定する。各長さ8、残余全長24。
:::

# 四様体と持上げ
%%%
tag := "classical-4"
%%%

:::proposition "Elliptic" (uses := "Normal, Support")
`prop:pg-split-elliptic`　分離型と純楕円型。滑らかな二平面三次からXと階数4の構造を得る。退化因子は被約既約正規な反標準join。両曲線上の重複度3、被約特異台、被約零点、modular場の非消滅まで示す。
:::

:::proposition "Hessian" (uses := "Elliptic")
`cor:pg-cubic-fourfold-elliptic`　Hessian判定。三次四様体で一般階数4の存在、滑らかな二平面三次への分離、周囲のHessian階数3以下の軌跡が平面を含むことの同値と全構造の純楕円性を示す。外部定理の必要な方向を証明する。
:::

:::proposition "Reducible" (uses := "Normal")
`ex:pg-reducible-hessian-no-rank-four`　可約Hessianの反例。原稿の四変数の立方和から和の立方を引いた式に二つの立方を足し、滑らかさ・Hessianの可約性・対称化行列の計算と一般階数4の不存在を証明する。
:::

:::proposition "Lifting"
`prop:pg-triple-lifting-obstruction`　高次消失を保つ持上げ。任意次数dの滑らかな超曲面と空でない滑らかな中心で各連結成分が正次元とする。rが2以上でIのr−1乗のH¹を成分上の定数の対角商と同定し、twist dの完全列、障害の消滅と一意な持上げの同値を示す。
:::

:::proposition "Obstruction" (uses := "Lifting")
`cor:pg-split-lifting-obstruction`　二成分の非零障害。分離型の二楕円曲線に沿う三重消失でgの制限の障害類が対角商で(0,1)の類に一致し、同時持上げが存在しない。
:::

# スキームとモジュライ
%%%
tag := "classical-5"
%%%

:::lemma_ "Family" (uses := "Represent, Jacobi")
補助課題　族におけるJacobi方程式。滑らかな三次の開集合上で外積三乗とO(−1)のテンソル積を使い、方程式のスカラー変更、PGL作用、非被約底を含む任意の底変換とJacobi零スキームの整合を示す。
:::

:::proposition "Fixed" (uses := "Family")
`prop:pg-fixed-stack-algebraic`　固定商スタック。自己同型群の有限エタール性、固定商の有限型DM性、既約成分集合と固定スキームの成分の軌道集合の全単射を示す。
:::

:::theorem "Relative" (uses := "Fixed")
`thm:pg-relative-stack-algebraic`　相対商スタック。有限型DM性と三次超曲面のスタックへの有限型アフィン忘却射を示す。指定点での2ファイバーは固定スキーム、残余gerbe上では固定スタック。
:::

:::theorem "FermatScheme" (uses := "Normal, Blocks, Numbers") (lean := "NcCubic.Paper.fermatScheme")
`thm:pg-fermat-relative-count`　第1項 固定Fermatスキーム。各部分の大きさが3以上の集合分割と成分の全単射、Grassmann錐の積、次元3N−8k、一般階数2k、制限付きStirling数の和、零を除いた成分数の不変性を証明する。
:::

:::proof "FermatScheme"
Fermat 三次式では混合 Hessian 条件から異なるブロックの座標支持は交わらない。三元以上の部分からなる各集合分割に対し、Plücker 座標を加えた像の素イデアルを作る。零点定理と小行列式の関係式から自己括弧イデアルの根基がそれらの交わりで、異なる分割間に包含がないことを示す。各被約成分を全可換複素代数上で Grassmann 錐の積と同定し、稠密な主開上の座標から次元 3N − 8k と一般階数 2k を得る。原点を除いても全成分が残り、分割の部分数で数え分けた和が成分数を与える。
:::

:::theorem "FermatStack" (uses := "FermatScheme, Fixed")
`thm:pg-fermat-relative-count`　第2項 固定Fermat商。自己同型群の単項行列表示から各部分3以上の整数分割と成分の対応、生成関数と零を除く場合の個数を証明する。
:::

:::theorem "RelativeCount" (uses := "Relative, Normal, Blocks, Numbers")
`thm:pg-fermat-relative-count`　第3項 相対成分。各一般階数2kの被約層の閉包が一つずつ成分を与え、総数はNを3で割った商。許容単項式・軌道次元から原稿の次元式と相互非包含を示し、零を除いても個数は同じ。
:::

# 非楕円型成分
%%%
tag := "classical-6"
%%%

:::lemma_ "Smooth" (lean := "NcCubic.Paper.smooth")
`ne:smooth`　節点型と尖点型の五次元例。指定された二つの七変数三次式の全偏微分の共通零点が原点のみであることを示す。
:::

:::proof "Smooth"
二つの七変数三次式を実際に偏微分する。中心座標を u と書く。
u が非零なら、中心方向の微分方程式を9倍し他の六式を使うと、正の整数と u の平方の積が零となる。
u が零のときは全座標が零であり、逆に原点では全偏微分が消える。
:::

:::lemma_ "Minor" (lean := "NcCubic.Paper.minor")
`ne:rank`　線形化の階数33。Jacobiの微分から両行列を構成。35列のうち012と345を除く小行列式が順に2^24·3^12と−2^33·3^12となる行選択、階数33と核Lを示す。
:::

:::proof "Minor"
昇順三つ組の35本の外積から全三重ベクトルへの線形同型を与える。両三次式の三階微分を求め、Jacobi 係数の摂動の一次項が行列作用であることを示す。指定二列の消滅を検証し、残る33列に対し行を明示する。置換符号・三角性・対角積を整数で検証して行列式を得る。複素数への移送で階数を求め、核を元の外積空間に戻す。
:::

:::theorem "Nonelliptic" (uses := "Smooth, Minor, Represent, BlockRank, Blocks") (lean := "NcCubic.Paper.nonelliptic")
`ne:main`　非楕円型既約成分。双対数上の接空間と方程式の比較からLが被約成分で和の点で固定スキームが滑らかと示す。両係数非零なら階数4、節点または尖点とFermatの型が内在的である。
:::

:::proof "Nonelliptic"
二つの滑らかな五次元三次超曲面について、大域双ベクトルの線形表示で全開集合の Schouten 自己括弧の係数イデアルを計算する。双対数点は線形化の核に対応し、その次元は2である。平面を横断する33個の方程式の係数行列を和の点で単位行列に取り、その行列式で局所化すると平面の座標環に一致する。平面の核は極小素イデアルで和の点では滑らかである。両係数が非零な点は稠密で、この二例の一般階数は標準表示から直接4になる。縮約の外積平方で二つの平面を復元し、制限の局所方程式と接錐から節点・尖点と滑らかな Fermat 曲線を区別する。
:::

# 完全交叉と関連する存在定理
%%%
tag := "classical-7"
%%%

:::lemma_ "Vanishing"
`lem:ci-low-twist-vanishing`　低いtwistでの消滅。次元nが2以上の滑らかな複素射影完全交叉で1≤p＜nかつt≤pならp次微分形式のtwist tの大域切断が消える。
:::

:::theorem "CI" (uses := "Vanishing")
`thm:ci-poisson-existence`　完全交叉の存在判定。次元3以上、一次式を除いた滑らかな複素射影完全交叉で非零双ベクトルの存在、非零正則Poisson構造の存在、多重次数が空列・(2)・(3)・(2,2)のいずれかであることの三者同値。
:::

:::proposition "Toric"
`prop:toric-poisson`　正規トーリック多様体。次元2以上で特異な場合も含め非零の代数的Poisson括弧を構成し、滑らかなら接層外積の切断を与える。
:::

:::theorem "Homogeneous"
`thm:homogeneous-poisson`　射影斉次多様体。次元2以上の滑らかな連結複素射影斉次多様体で非零正則Poisson構造を構成する。
:::
