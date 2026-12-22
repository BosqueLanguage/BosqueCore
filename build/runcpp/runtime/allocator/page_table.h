#pragma once

#include "../../common.h"

namespace ᐸRuntimeᐳ
{
	class PageTable {
	public:
		PageTable();
		void insert(void* addr);
		bool contains(void* addr) const;
	private:
		static constexpr size_t VIRTUAL_ADDR_SIZE = 48;
		static constexpr size_t VARIANT_ADDR_BITS = 
			VIRTUAL_ADDR_SIZE - GC_BITS_IN_ADDR_FOR_PAGE;

		// we store pointers at each position so rshift by 3 accounts for 8 byte
		// pointer size
		static constexpr size_t BITS_PER_LEVEL = GC_BITS_IN_ADDR_FOR_PAGE >> 3;

		static constexpr size_t NLEVELS = 
			std::ceil((float)VARIANT_ADDR_BITS / (float)BITS_PER_LEVEL); 
		static constexpr uintptr_t MASK = (1 << BITS_PER_LEVEL) - 1;
	
		void** root;

		static size_t index(uintptr_t addr, size_t shift) 
		{ 
			return (addr >> shift) & PageTable::MASK; 
		}

	};
}
