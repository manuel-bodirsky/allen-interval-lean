module

public import Allen.Finite

public section
namespace Allen
theorem triangle_count : triangles.length = 409 := by decide +kernel
theorem table_count : tables.length = 251 := by decide +kernel
theorem idem_count : idem.length = 63 := by decide +kernel
theorem image_masks : images =
    [0,1,4,8,12,13,16,17,20,24,28,29,32,33,36,40,44,45,60,61,63] :=
  by decide +kernel

theorem equivalences :
    images.map equivMasks =
      [[],[],[],[],[],[],[],[16],[16],[16],[16],[16],[],
       [32],[32],[32],[32],[32],[16,32],[16,32],[16,32]] :=
  by decide +kernel
end Allen
