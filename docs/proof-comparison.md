# 백진언·김지원의 증명과 이 프로젝트의 증명

**한국어** · [Read in English](proof-comparison.en.md)

두 증명은 같은 질문에 답한다. 변 길이 $s>1$인 정육각형 전체를 임의의 위치와 방향에 놓은 일곱 닫힌 단위 정삼각형으로 덮을 수 없다. 백진언·김지원의 2026년 9월 24일자 원고와 백진언의 9월 27일자 Lean 기록이 이 프로젝트의 11월 11일 증명 기록보다 앞선다. 아래 비교 대상은 두 저자의 69쪽 원고와 이 프로젝트의 기하·계산 증명이다. [백진언·김지원 원고](https://github.com/dylan0301/hexagon-cover-database/blob/47a136fcdb3b31d46d0bb1a54da81c2cf73b8222/arrange/paper_draft/main.pdf) · [백진언의 Lean 정리](https://github.com/jcpaik/hexagon-cover-formalization/blob/545a609e0225e664dc830310641f2ec0170ee181/HexagonCover/ClosedScaling.lean#L29-L51) · [이 프로젝트의 증명 안내](proof-guide.md)

외곽 여섯 조각을 $T_0,\ldots,T_5$, 중심을 담당하는 조각을 $C$라 한다. $E_i$는 육각형 꼭짓점 $u_i$에서 $u_{i+1}$로 가는 변이다. 두 이웃 외곽이 이 변에서 남긴 부분을 *틈*이라 부른다. 이 프로젝트에서 $M$은 $T_5$가 인접한 두 육각형 변을 따라 **실제로 덮는 길이 중 큰 값**이다.

### 1. 경계에 틈이 있을 때

| | 두 증명의 비교 |
|---|---|
| 같은 생각 | 외곽이 비운 경계는 중앙이 맡아야 한다. 이 의무를 그 조각이 이미 담아야 하는 점들과 결합한다. |
| 다른 방법 | 선행 원고는 여섯 반지름의 중점을 어느 조각이 맡는지로 나눈다. 우리는 양의 길이의 틈이 남는 변의 조합 아홉 가지로 나눈다. 여덟 경우에는 거리가 1을 넘는 두 점이 같은 중앙에 강제된다. $E_4$만 비면 $A=(-19/100,0)$가 닫힌 $T_2$에 속하는지 나눈다. 속하면 중앙의 필수 원판과 실제 조각의 접촉이 충돌한다. 밖이면 네 점이 같은 외곽 $T_1$에 강제된다. |
| 강한 점과 약한 점 | 우리는 어느 틈에서 어느 조각이 모순을 일으키는지 특정한다. 선행의 틈 논증은 육각형 둘레와 여섯 반지름의 덮임만 사용하며 한 점만 비는 열린 경계도 다룬다. 우리 논증은 양의 길이 틈과 육각형 내부 덮임을 사용한다. 단독 $E_4$에서 네 점을 $T_1$에 모으는 경로는 다르지만, 모인 네 점의 포위 불가능성은 선행 부록의 공식으로도 얻을 수 있다. |

[선행 틈 분류](https://github.com/dylan0301/hexagon-cover-database/blob/47a136fcdb3b31d46d0bb1a54da81c2cf73b8222/arrange/paper_draft/07_exhaustive_assembly.tex#L10-L24) · [선행 부록의 경계·방사선 공식](https://github.com/dylan0301/hexagon-cover-database/blob/47a136fcdb3b31d46d0bb1a54da81c2cf73b8222/arrange/paper_draft/A_structural_shared_local_signed_center_optimization.tex#L610-L729) · [우리의 틈 배제](../lean/HexagonCover/E4Complete.lean)

### 2. 경계가 모두 이어지고 $M$이 높을 때

| | 두 증명의 비교 |
|---|---|
| 같은 생각 | 경계를 덮으려면 외곽이 비우는 내부가 생긴다. 그 안에서 같은 중앙이 맡아야 하는 원판과 점들을 찾아 한 단위 정삼각형이 함께 담을 수 있는지 묻는다. |
| 다른 방법 | 선행은 이웃 사이 인계점에 따라 달라지는 아홉 점을 중앙에 강제하고 원판과 세 점을 이용한다. 우리 기하 증명은 $T_5$의 안쪽 지지선에서 두 점을 찾는다. $[\sqrt3/2,0.90)$에서는 $T_0,T_4$의 실제 경계 끝점, $[0.90,0.95)$에서는 $T_5$의 짧은 도달과 $T_0$의 끝점, $[0.95,1)$에서는 **$T_4$가 맡은 육각형 꼭짓점** $u_4$와 $T_0$의 경계 끝점까지의 거리를 쓴다. |
| 강한 점과 약한 점 | 선행은 해당 무틈 범위 전체를 아홉 점 논증 하나로 처리한다. 우리 기하 원고는 높은 $M$만 세 구간으로 나눈다. 선행의 열린 단위 중앙을 배제하려면 필요한 변 길이가 1 이상이면 충분하고, 우리의 닫힌 단위 중앙을 배제하려면 1보다 커야 한다. 두 원문제는 축척으로 동치이므로 이 부등호 차이가 더 강한 해결을 뜻하지 않는다. |

[선행 아홉 점 논증](https://github.com/dylan0301/hexagon-cover-database/blob/47a136fcdb3b31d46d0bb1a54da81c2cf73b8222/arrange/paper_draft/06_finite_enclosure_full.tex#L405-L559) · [우리 Lean에서 높은 범위를 묶은 정리](../lean/HexagonCover/HighMUpper.lean)

### 3. 경계가 모두 이어지고 $M$이 낮을 때

| | 두 증명의 비교 |
|---|---|
| 같은 생각 | 덮개가 존재하면 반드시 덮여야 할 유한 개의 점을 고르고, 같은 실제 조각이 그 점들을 함께 담을 수 있는지 따진다. |
| 다른 방법 | 선행 아홉 점은 모두 한 중앙에 들어가야 한다. 우리는 $2/3<M<\sqrt3/2$를 포함하는 열한 구간에 각각 점의 좌표를 고정한다. 한 점에 가능한 담당이 둘 이상이면 선택지를 각각 따라가고, 같은 조각에 쌓인 점들이 모순인지를 정확 산술로 검사한다. |
| 강한 점과 약한 점 | 우리 트리는 육각형 전체의 덮임 가정을 없애도 진술할 수 있는 유한점 결과를 준다. 대신 구간별 입력과 분기 인증을 요구한다. 유한점 덮기, 담당 분할, 구간별 고정 유리점 인증의 선례는 선행팀의 연구 기록에도 있다. |

[선행팀의 유한점 제안](https://github.com/dylan0301/hexagon-cover-database/blob/26c0abe355394047b2da90be80d96ee3830e55fd/prompts/20260603prooftreeExample.txt#L54-L60) · [선행팀의 구간별 고정점 인증 방법](https://github.com/dylan0301/hexagon-cover-database/blob/47a136fcdb3b31d46d0bb1a54da81c2cf73b8222/proof/3XXX_CE0/31XX_Nplus1/310X_all_Vd0/3102X_fable5proof/ab-set/hole_set_noncover.md#L267-L288) · [우리의 열한 구간 정리](../lean/HexagonCover/NVerifiedBands.lean)

구체적으로 $[0.81,0.83]$에서 고른 105점 중 39개는 담당 조각이 지정되고 66개는 어느 조각에나 맡길 수 있다. 원점에서 **$T_5$ 전체까지의 최단거리**가 $81\sqrt3/200$ 이상이면 모두 덮을 수 없다. 이 조건 하나를 지우면 동일한 105점과 담당을 만족하는 실제 일곱 조각이 있다. 이 유한점 진술에서는 구간 이름을 배치에 대한 별도 제약으로 붙이지 않는다. 이 사례의 차별점은 점을 썼다는 발상보다 **같은 입력에서 한 조각의 거리 조건이 가능 여부를 바꾼다는 양쪽 증거**에 있다. [105점 입력·배치·검산 자료](../finite/README.ko.md)

2026년 11월 18일까지 검토한 선행 자료에서는 이 특정 거리 조건부 배제를 직접 유도하는 논증을 찾지 못했다. 9월 26일 혼합본이 인용한 105쪽 원고 P2와 2005년 제안 논문의 전문은 미확인이다. 따라서 이 유한점 명제의 세계 최초성은 미확정이다. [혼합본의 P2 서지, 16쪽](https://raw.githubusercontent.com/jcpaik/hexagon-cover-formalization/545a609e0225e664dc830310641f2ec0170ee181/hexagon_hybrid_proof.pdf#page=16) · [2005년 학술지 목차](https://geombina.uccs.edu/past-issues/volume-xv)
