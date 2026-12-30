"""Join the TeX-to-Lean reading guide to the fresh source and axiom records."""
from pathlib import Path
import re
guide = [
    (112, '平均度构造', ('Example.subdivision', 'Example.average_example')),
    (123, '定理 1 [linear]  PDF 第 2 页', ('theorem1', 'linear_real')),
    (128, '指定边与平方根推论', ('prescribed', 'spacing_prescribed')),
    (151, '定理 2 [exact]  PDF 第 2 页', ('theorem2', 'exact_minimum')),
    (159, '下界可达', ('Example.cell_edges', 'Example.Cells.spectrum', 'Example.Cells.degree', 'Example.any_contractions', 'Example.sharp_family')),
    (206, '和集与交替三角不等式', ('sum_lower', 'alternating_triangle')),
    (217, '引理 2.1 [links]  PDF 第 3 页', ('lemma2_1',)),
    (332, '引理 2.2 [chords]  PDF 第 4 页', ('lemma2_2',)),
    (348, '弦覆盖的四倍界', ('Segment.quarter',)),
    (410, '引理 3.1 [cover]  PDF 第 5 页', ('lemma3_1_path', 'RingOrder.lemma3_1_cycle')),
    (503, '引理 3.2 [count]  PDF 第 5 页', ('Segment.lemma3_2',)),
    (511, '引理 3.3 [change]  PDF 第 6 页', ('Shorten.lemma3_3', 'Shorten.lemma3_3_full')),
    (541, '引理 3.4 [one]  PDF 第 6 页', ('Segment.lemma3_4',)),
    (594, '引理 3.5 [pair]  PDF 第 7 页', ('Links.Tracks.lemma3_5',)),
    (595, '双路计数', ('Links.Tracks.lemma3_5_first', 'Links.Tracks.lemma3_5_second')),
    (695, '引理 3.6 [cyclic]  PDF 第 7 页', ('lemma3_6',)),
    (761, '单区间与成对区间的计数', ('Dense.interval_sum', 'Segment.count_finite')),
    (884, '引理 3.7 [flat]  PDF 第 9 页', ('Mesh.lemma3_7', 'Mesh.subdivision')),
    (949, '引理 3.8 [add]  PDF 第 10 页', ('Raise.lemma3_8', 'Raise.lemma3_8_integer', 'Raise.choose_parameters', 'Raise.star_estimate')),
    (1099, '两弦和四弦换路', ('Shorten.switch_two', 'Shorten.switch_four', 'Shorten.Exchange.realize')),
    (1232, '引理 3.9 [regular]  PDF 第 13 页', ('Arrangement.lemma3_9', 'Arrangement.RegularData.full')),
    (1271, '引理 3.10 [cheap]  PDF 第 13 页', ('Shorten.lemma3_10',)),
    (1478, '引理 3.11 [smooth]  PDF 第 15 页', ('Shorten.lemma3_11',)),
    (1686, '长路计数', ('Shorten.longer', 'Shorten.lemma3_3_full')),
    (1712, '引理 4.1 [stability]  PDF 第 18 页', ('lemma4_1',)),
    (1720, '有标记与无标记的估计', ('Cutting.marked_estimates', 'Cutting.plain_estimates')),
    (1782, '精确界的收尾', ('RingOrder.ladder_subset', 'RingOrder.short_chord', 'RingOrder.finish', 'RingOrder.sharp_of_many', 'theorem2_of_stability')),
]
def write_index(out):
    rows=(out/'sources.txt').read_text().splitlines()
    sources={r[0]:r[1:] for r in (x.split('\t') for x in rows[1:])}
    proof=(out/'axioms.txt').read_text()
    audits=dict(re.findall(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])",proof,flags=re.M))
    if set(sources)!=set(audits):
        raise RuntimeError(('Audit names differ',set(sources)^set(audits)))
    result=['Cycle_Lengths_LYZ(3).tex 原稿与 Lean 声明对照\n',
        '两条定理和十四条引理均以 TeX 行号和原标签定位。其他行号用于查找相应段落。\n',
        '每条声明后依次给出工程内的文件、源码行号、逐项公理审计输出。数学表述上的调整见 README.md。\n']
    for line,title,names in guide:
        result.append(f'\n原稿第 {line} 行  {title}\n')
        for n in names:
            key='CycleLengths.'+n
            kind,file,num=sources[key]
            if kind not in ('theorem','lemma'):
                raise ValueError(key)
            result.append(f'  {key}\n    {file}  第 {num} 行\n    {" ".join(audits[key].split())}\n')
    (out/'coverage.txt').write_text(''.join(result))
    print('Index and audit names agree for all',len(sources),'declarations.')
if __name__=='__main__':
    write_index(Path(__file__).resolve().parent/'verification')
