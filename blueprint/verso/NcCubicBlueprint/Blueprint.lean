import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import NcCubic
import NcCubicBlueprint.Chapters.Foundations
import NcCubicBlueprint.Chapters.LieTheory
import NcCubicBlueprint.Chapters.Completion
import NcCubicBlueprint.Chapters.Classical

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "滑らかな三次超曲面の Poisson 構造：Blueprint" =>
%%%
tag := "nc-cubic-blueprint"
%%%

2026-12-27 / Blueprint v1.31.0

`paper/poisson-cubic.json` に固定した `poisson-cubic` A-v66 の本文・付録にある
定理・補題・命題・系・例をすべて形式化する。分類を扱う3章の節番号・定理番号は、
分類の参照版 `paper/cubic_poisson_paper_20261104.pdf` に従う。

*参照版の定理1.1(3)を証明済み。* 分類の19課題は正規形と逆構成を与える。
A-v66 の一般階数を含む正規形定理とその先の結果は `Classical.lean` にまとめた。本文・付録の全39項目に対して Lean の証明を与えた。

斉次 Casimir と不変超平面の計算は、多項式括弧とチャートの比較から直接得る。

退化イデアル層の等号は各標準チャートの全商環での外積の消滅により検証する。
元の超曲面上の括弧から構成した退化スキームと正規形での表示を同定し、
Bondal の次元下界を満たす既約成分の存在を示した。

# 目標と規約
%%%
tag := "target"
file := "target"
%%%

$`V` を複素 $`N\ge5` 次元空間、$`0\ne F\in\operatorname{Sym}^3V^*`、
$`X=V(F)\subset\mathbf P(V)` を滑らかとする。$`\dim X=N-2\ge3` である。
$`F` を固定して Poisson 切断 $`\pi_X` を定数 trivector $`P` で表示するとき、
非零の $`\pi_X` に対し、ある $`k\ge1`、$`m\ge0` と線形座標が存在して

$$`N=3k+m,\qquad P=\sum_{s=1}^k\partial_{x_{s1}}\wedge\partial_{x_{s2}}\wedge\partial_{x_{s3}},\qquad F=\sum_{s=1}^k f_s(x_s,u)`

となることと、その逆構成を証明する。各 $`f_s` は全次数3、同じ中心変数
$`u=(u_1,\ldots,u_m)` を共有してよい。斉次座標のアフィン錐上の表示では、括弧は

$$`\{x_{s1},x_{s2}\}=\partial_{x_{s3}}f_s,\quad\{x_{s2},x_{s3}\}=\partial_{x_{s1}}f_s,\quad\{x_{s3},x_{s1}\}=\partial_{x_{s2}}f_s`

で、異なる active ブロックの間と $`\{u_\alpha,-\}` は0。
$`m=0`、$`k=1` を排除しない。座標・ブロック順序・中心三次式の配分の一意性は主張しない。

A-v66 では、$`2k` が周囲の射影空間と $`X` 上の一般階数であることも `NcCubic.Paper.normal` で証明した。
錐上の各ブロックの階数を加え、Euler 直線で割る際の階数変化を調べた。
`ChartEvaluation.genericRanks` は標準表示の下でこれを構造層の括弧まで移す。
両側に任意の正則関数の有限族を取り、行列の階数の上界とその達成を同時に要求する。

`NcCubic.Paper.bondal` は非零の低階数軌跡に含まれる曲線の結合を構成し、
零の場合と合わせて次元下界を与える。成分数定理は固定スキームと二つの商を区別する。

一般の三次式で高階数を除く議論は `Generic`、特別な四様体で Hessian の
可約性だけでは高階数を強制しない反例は `Reducible` にある。
与えられた非零切断を正規形にした基底で、第一積分を元の射影空間と超曲面上に構成できる。
この二つの写像は重み付き射影スキームへの優越的な有理写像であり、
底の稠密開集合の各閉点で、ファイバーの最大階数部分は空でない。
`Integrals` で同定した解析的な葉のうち、一般の葉の消滅イデアルを
`Closure` で求めた。`Threefold` では Fermat 三様体の残余零点を調べ、
`Elliptic` では分離型四様体の二つの楕円曲線に沿う退化を記述した。
中心変数があれば、平面制限に仮定を置かずに、葉の閉包が飽和後のどの成分かを指定できる。
平面制限が零の一ブロックでは一般葉の閉包が残余二次曲面となる。
分離型四様体では退化因子の特異スキームの横断長が8となる。

`ZeroCI` は残余零点の完全交叉と一般の滑らかさを、
`Hessian` は階数軌跡に含まれる平面と分離表示の同値を与える。全ての Hessian に対する自己共役行列に階数3のものがあることも同値である。
`Family` は非被約な底に対しても相対 Jacobi 零スキームを扱う。

`Lifting` は中心の各連結成分における定数で障害を計算し、
消失次数を保つ持上げの存在と一意性を判定する。
`Toric` はトーラス作用の微分の外積から特異点を含む多様体上に括弧を構成する。

`Obstruction` は二つの平面三次曲線に沿う障害が (0,1) の類となることを示す。
`Vanishing` は滑らかな射影完全交叉上の低い捻りの微分形式を扱う。

`CI` は錐上の随伴と Jacobi 行列式を使い、存在と次数の判定を示す。
`Homogeneous` は軌道の微分と固有ベクトルを用いて存在を示す。
固定商では自己同型の線形化と、有限定数群の切断による押し出しの記述を得た。
商スタックの点空間を軌道空間と同定した。
`FermatStack` は整数分割による成分の分類と母関数、零構造の補集合を扱う。
集合分割の指数型母関数と比較表の全8行も確かめた。
Fermat 型の固定商の各成分で、整数分割の部分数を二倍した階数の
相対階数層の逆像が稠密となる。一般の三次では固定商は既約である。
相対商では商を取る前の次元と成分、座標変換群の滑らかさと次元を求めた。
射影線形群の矢を復元し、二つの表示の商が同値であることを証明した。
始点と終点を与える写像の不分岐性、商の標準射の自己引戻しと
切片におけるエタール性の判定を得た。Stacks 06N3 により被覆するエタール切片を
構成した。`RelativeCount` は商の階数層とその閉包の Krull 次元が原典の式に等しいことを示す。
二つの被約な階数層における作用の制限と商の同値も示した。
Stacks 04TK から小さい代数的モデルを構成し、固定商の有限型 DM 性と成分の軌道による表示を証明した。
相対商では座標変換による正則な括弧の押し出しと射影線形群の作用が一致し、
対の自己同型の層は三次式の安定化群の有限エタール閉部分群で表される。
三次式と対の商の有限型 DM 性を示し、04Y5 を使って忘却射の表現可能性と有限型アフィン性を得た。
指定点と残余 gerbe に沿う 2-ファイバーを、それぞれ Poisson スキームと固定商と同定した。
相対商の各階数層の閉包が成分となり、零構造を除いても同じ添字が使える。

# 実装の道筋
%%%
tag := "roadmap"
file := "roadmap"
%%%

1. 多項式基盤：P0・P1 を実装し、P4 の基点自由性、P2 の低次数 syzygy 消滅、
   P3 の符号を含む Jacobi の線形化へ進む。
2. 独立な線形代数・Lie 理論：L0 の非退化形式の存在、L1 の support 上の構成、
   L3・L4 の証拠の存在、L5 の三次元ブロック分解を順に示す。
3. アフィン分類：P5 で多項式を分解し、P6b の複数ブロックの逆構成と合わせて A を証明する。
4. 幾何への接続：G0 の表示、G1 の Jacobi 持上げ、G2 の比較・降下を証明して T を閉じる。
5. 古典論の全体：一般階数から退化・葉・Bondal 下界、固定・相対モジュライへ進む。
   付録の完全交叉などの結果も対象に含める。

アフィン核心に加え、G0–G2の幾何学的表示・持上げ・比較と分類定理Tまで接続した。
既存 API と未確認の適用条件は `docs/LIBRARIES.md` に分けて記録する。
ファイル候補は将来の配置案であり、存在する Lean 宣言の一覧ではない。

# 読み方と検証
%%%
tag := "verification"
file := "verification"
%%%

各課題のラベルは `blueprint/tasks.json` の課題と一対一に対応する。
そこに依存関係・受入条件・状態・検証済み宣言を置き、本文の依存辺と照合する。
L群は一般の基点自由な形式族についての補題群で、P3・P4 との結合は A で行う。
未証明の設計には証明完了を表すディレクティブを付けない。
命題の定義や一つの補助定理の検証だけで課題を完了にしない。

ルートの `lake build` は証明ライブラリ、公理監査、Stacks アダプター、依存グラフの照合、
この HTML と LuaLaTeX PDF の生成を実行する。参照版の分類は
`bash scripts/check.sh --normal-form`、A-v66 全体の完成は
`bash scripts/check.sh --complete` で別々に判定する。

{include 0 NcCubicBlueprint.Chapters.Foundations}
{include 0 NcCubicBlueprint.Chapters.LieTheory}
{include 0 NcCubicBlueprint.Chapters.Completion}
{include 0 NcCubicBlueprint.Chapters.Classical}

{blueprint_graph}

{blueprint_summary}
